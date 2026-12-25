{-# LANGUAGE OverloadedStrings #-}

module Language.PHP.Parser.Statement
  ( parseProgram
  , parseProgramBody
  , parseStmtWithConst
  , parseClassMember
  , parseClassMemberInContext
  , ClassContext (..)
  , parseExpr
  , parseExprWithGrammarDeferred
  , parseParam
  , parseParamInContext
  , ParamContext (..)
  , parseAttributes
  , parseAttributeGroup
  , parseAttribute
  , parseArg
  ) where

import Control.Applicative ((<|>), optional)
import Control.Monad (void, when, unless)
import Data.Bits ((.&.), (.|.), complement, xor)
import Data.Char (digitToInt, isAlpha, isHexDigit)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BSC
import Data.Maybe (fromMaybe, isJust, isNothing)
import Data.Monoid (Any (..))
import qualified Data.Set as S
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import Text.Read (readMaybe)
import qualified Language.PHP.Parser.Megaparsec as M
import qualified Text.Megaparsec.Char as C

import Language.PHP.AST
import Language.PHP.Fold (queryExpr, queryStmt, transformExprChildren, allExprs, exprChildren, stmtChildren, foldStmt)
import Language.PHP.Span (Span (..), SourcePos (..), combineSpans)
import Language.PHP.Parser.Lexer
import qualified Language.PHP.Parser.ControlFlow as Flow
import Language.PHP.Parser.Type
  ( parseType
  , parseReturnType
  , disallowedPropertyType
  , disallowedConstantType
  , isSetParamTypeCompatible
  )
import Language.PHP.Parser.Internal
  ( Grammar (..)
  , Grouping (..)
  , ParsedExpr (..)
  , parseGroupedExprWithGrammar
  , parseListTargetWith
  , parseAttributesWith
  , parseAttributeGroupWith
  , parseAttributeWith
  , parseArgWith
  , parseParamList
  , hasEmptyDestructure
  , isAssignableGrouped
  , isListAssignable
  , isWritableGrouped
  , isThisVarName
  , isThisVar
  , assignsToThis
  , isPromotedParam
  , findPromotedPropertyCollision
  )

-- | Expression parser with full statements, parameters, and class members in closures and anonymous classes.
--
-- Closure diagnostics are deferred while parsing and validated after pruning,
-- so a runtime short-circuit can discard an operand before its closures are
-- checked. Callers that already deferred (parameter, property and constant
-- initializers) validate the whole initializer themselves.
parseExpr :: Parser (Expr Span)
parseExpr = peExpr <$> parseGroupedExprDeferred

-- | Parse an expression with an explicit grammar knot and the same deferred
-- closure validation as 'parseExpr'. Public expression entry points use this
-- so folded constant branches can discard closures before they are checked.
parseExprWithGrammarDeferred :: Grammar -> Parser (Expr Span)
parseExprWithGrammarDeferred grammar = do
  deferred <- paramDefaultCheckSuppressed
  parsed <- withSuppressedParamDefaultCheck (parseGroupedExprWithGrammar grammar)
  let expr = peExpr parsed
  namespace <- getCurrentNamespace
  let magicCtx = emptyMagicContext { magicNamespace = namespace }
  when (not deferred && hasClosureSyntax expr && hasDeferredClosureProblem magicCtx expr) $
    modifierError "Closures in constant expressions must be static"
  pure expr

-- | Parse a grouped expression whose result is used as a statement target
-- (@unset@, @foreach@) with the same deferral as 'parseExpr': nested parameter
-- defaults and member initializers are validated after pruning folded constant
-- branches.
parseGroupedExprDeferred :: Parser ParsedExpr
parseGroupedExprDeferred = do
  deferred <- paramDefaultCheckSuppressed
  parsed <- withSuppressedParamDefaultCheck parseGroupedExpr
  let expr = peExpr parsed
  namespace <- getCurrentNamespace
  let magicCtx = emptyMagicContext { magicNamespace = namespace }
  when (not deferred && hasClosureSyntax expr && hasDeferredClosureProblem magicCtx expr) $
    modifierError "Closures in constant expressions must be static"
  pure parsed

parseGroupedExpr :: Parser ParsedExpr
parseGroupedExpr = parseGroupedExprWithGrammar Grammar
  { gBody   = parseMixedBody
  , gMember = \ro -> parseClassMemberInContext (AnonClassContext ro)
  , gParam  = parseParamInContext NonConstructorParam
  }

-- | Attributes #[ ... ]
parseAttributes :: Parser [AttributeGroup Span]
parseAttributes = parseAttributesWith parseExpr

-- | Single attribute group #[ ... ]
parseAttributeGroup :: Parser (AttributeGroup Span)
parseAttributeGroup = parseAttributeGroupWith parseExpr

-- | Attribute within a group
parseAttribute :: Parser (Attribute Span)
parseAttribute = parseAttributeWith parseExpr

-- | Single call argument
parseArg :: Parser (Arg Span)
parseArg = parseArgWith parseExpr

-- | Parse a complete PHP program, handling optional opening tags, inline HTML, and statements.
-- Nothing precedes a program, so its trivia is whatever follows the last
-- statement: comments with no later node to lead.
parseProgram :: Parser (Program Span)
parseProgram = Flow.withFileScope $ do
  (sp, stmts) <- spanned parseProgramBody
  takeTrivia >>= recordTrivia sp
  pure (Program sp stmts)

-- | Parse a statement list that switches between PHP code and inline HTML.
-- A file begins in HTML mode, exactly as PHP's lexer does, and only a close
-- tag returns the parser to it -- so an open tag met in code mode is an
-- ordinary @<@ and a parse error, never a silent transition (Issue #271).
parseProgramBody :: Parser [Stmt Span]
parseProgramBody = parseRegion (HtmlRegion parseCodeChunks)

data CodeRegion
  = HtmlRegion (Parser [Stmt Span])
  | PhpRegion

-- | Statements in code mode, until a close tag or end of input. A close tag
-- returns the parser to HTML mode, where the next open tag -- an ordinary
-- @<@ everywhere else -- may open a new region.
parseCodeChunks :: Parser [Stmt Span]
parseCodeChunks = parseRegion PhpRegion

parseRegion :: CodeRegion -> Parser [Stmt Span]
parseRegion PhpRegion =
  (parseCloseTag *> parseRegion (HtmlRegion parseCodeChunks) >>= \html -> (html ++) <$> parseCodeChunks)
  <|> (do
    isEof <- (True <$ M.lookAhead M.eof) <|> pure False
    if isEof
      then pure []
      else (:) <$> parseStmtWithConst <*> parseCodeChunks)
parseRegion (HtmlRegion k) = do
  (sp, html) <- spanned takeUntilPhpTag
  let htmlStmts = if null html then [] else [StmtInlineHtml sp (T.pack html)]
  when (not (null html) && not (isLeadingShebang sp html)) $ do
    markScriptStatement
    markNonDeclareContent
    markNamespaceBlockingContent
  isEof <- (True <$ M.lookAhead M.eof) <|> pure False
  if isEof
    then pure htmlStmts
    else do
      isShortEcho <- (True <$ M.try (C.string "<?=")) <|> pure False
      if isShortEcho
        then do
          echoStmt <- parseShortEchoBody
          markScriptStatement
          markNonDeclareContent
          markNamespaceBlockingContent
          rest <- k
          pure (htmlStmts ++ echoStmt : rest)
        else do
          _ <- parseOpenTag
          sc
          rest <- k
          pure (htmlStmts ++ rest)

-- | Parse an opening tag, excluding the whitespace and comments after it,
-- so callers can backtrack over the tag without hiding errors in that trivia.
parseOpenTag :: Parser ()
parseOpenTag =
  (M.try (C.string' "<?php") *> (phpCodeWhitespace1 <|> void M.eof))
    <|> (C.string "<?" *> M.notFollowedBy (C.char '=') *> M.notFollowedBy (C.string "php"))

parseCloseTag :: Parser ()
parseCloseTag = do
  _ <- C.string "?>"
  consumeCloseTag
  -- PHP suppresses the newline immediately following a close tag,
  -- matching its lexer's NEWLINE rule: "\r\n" as a pair, "\n", or "\r".
  _ <- optional (C.char '\n' <|> (C.char '\r' *> optional (C.char '\n') *> pure '\n'))
  pure ()

-- | A statement may end with a semicolon or an immediately following close tag.
-- Leave the close tag for the statement list's mode driver, which switches to
-- HTML mode there.
statementTerminator :: Parser T.Text
statementTerminator = semi <|> (M.lookAhead (C.string "?>") *> noteCloseTagTerminator *> pure ";")

-- | The body of a short echo tag, after its @<?=@ opener. @<?=@ is @echo@,
-- so it takes the same comma-separated expression list.
parseShortEchoBody :: Parser (Stmt Span)
parseShortEchoBody = do
  sc
  firstExpr <- parseExpr
  moreExprs <- M.many (comma *> parseExpr)
  _ <- statementTerminator
  let lastExpr = if null moreExprs then firstExpr else last moreExprs
      echoSpan = combineSpans (annotation firstExpr) (annotation lastExpr)
  pure (StmtEcho echoSpan (firstExpr : moreExprs))

-- | Parse a statement list that can switch between PHP and inline HTML.
-- Close/open tag transitions are not represented as empty statements; only
-- non-empty HTML chunks become 'StmtInlineHtml' nodes. A bare open tag inside
-- code is a parse error (Issue #271), not a silent transition.
parseMixedBody :: Parser [Stmt Span]
parseMixedBody = parseMixedBodyWith parseStmt

parseMixedBodyWith :: Parser (Stmt Span) -> Parser [Stmt Span]
parseMixedBodyWith stmtParser = concat <$> M.many (
  parseHtmlChunk
  <|> ((\s -> [s]) <$> stmtParser))
  where
    -- A close tag returns the parser to HTML mode: the inline HTML that
    -- follows ends at the next tag, which alone may open the next region.
    parseHtmlChunk = M.try parseCloseTag *> parseRegion (HtmlRegion (pure []))

-- | A shebang is not a statement. PHP skips a leading @#!@ line before the
-- file statement list, so it does not push a following namespace out of place.
isLeadingShebang :: Span -> String -> Bool
isLeadingShebang sp html =
  posOffset (spanStart sp) == 0 && isShebangLine html
  where
    isShebangLine ('#':'!':rest) =
      case span (not . isNewline) rest of
        (_, []) -> True
        (_, '\r':'\n':after) -> null after
        (_, nl:after) -> isNewline nl && null after
    isShebangLine _ = False
    isNewline c = c == '\n' || c == '\r'

takeUntilPhpTag :: Parser String
takeUntilPhpTag = do
  isTag <- (True <$ M.lookAhead (C.string "<?php" <|> C.string "<?=" <|> (C.string "<?" <* M.notFollowedBy (C.char '=')))) <|> pure False
  isEof <- (True <$ M.lookAhead M.eof) <|> pure False
  if isTag || isEof
    then pure []
    else do
      c <- M.anySingle
      (c :) <$> takeUntilPhpTag

-- | Parse a single statement.
parseStmt :: Parser (Stmt Span)
parseStmt = parseStmtWith False

parseStmtWithConst :: Parser (Stmt Span)
parseStmtWithConst = parseStmtWith True

parseStmtWith :: Bool -> Parser (Stmt Span)
parseStmtWith allowConst = do
  stmt <- withStatement (parseStmtCore allowConst)
  case stmt of
    StmtDeclare {} -> pure ()
    StmtEmpty {} -> markNonDeclareContent
    _ -> markNonDeclareContent *> markNamespaceBlockingContent
  pure stmt

parseStmtCore :: Bool -> Parser (Stmt Span)
parseStmtCore allowConst =
  parseNamespace
  <|> parseUse
  <|> parseClass
  <|> parseInterface
  <|> parseTrait
  <|> parseEnum
  <|> parseFunction
  <|> (if allowConst then parseConstStmt else M.empty)
  <|> parseIf
  <|> parseWhile
  <|> parseDoWhile
  <|> parseFor
  <|> parseForeach
  <|> parseSwitch
  <|> parseTry
  <|> parseBlock
  <|> parseEcho
  <|> parseGlobal
  <|> parseStaticStmt
  <|> parseBreak
  <|> parseContinue
  <|> parseReturn
  <|> parseThrowStmt
  <|> parseDeclare
  <|> parseGoto
  <|> parseUnset
  <|> parseEmptyStmt
  <|> M.try parseHaltCompiler
  <|> parseLabel
  <|> parseExprStmt

-- | Declare directive statement: declare(...) ; or declare(...) { ... } or declare(...): ... enddeclare;
parseDeclare :: Parser (Stmt Span)
parseDeclare = withSpan $ do
  keyword_ "declare"
  directives <- parens (parseDeclareDirective `M.sepEndBy1` comma)
  hasStrictTypes <- pure (any isStrictTypesDirective directives)
  inPrologue <- inDeclarePrologue
  when (hasStrictTypes && not inPrologue) $
    fail "strict_types declaration must be the very first statement in the script"
  when (any isEncodingDirective directives && not inPrologue) $
    fail "Encoding declaration pragma must be the very first statement in the script"
  bodyBranch directives
  where
    parseDeclareDirective = withSpan $ do
      name <- identifier
      _ <- symbol "="
      val <- parseExpr
      validateDirectiveValue name val
      pure (\sp -> DeclareDirective sp name val)

    validateDirectiveValue name val
      | isStrictTypesName name =
          unless (isStrictTypesValue val) $
            fail "strict_types declaration must have 0 or 1 as its value"
      | isEncodingName name =
          unless (isEncodingValue val) $
            fail "Encoding must be a literal"
      | otherwise =
          unless (isLiteralValue val) $
            fail ("declare(" <> T.unpack (directiveName name) <> ") value must be a literal")

    -- PHP folds a concatenation of literals into a single literal while
    -- parsing, so the encoding value may be any literal or chain of them.
    isEncodingValue (ExprLit _ _) = True
    isEncodingValue (ExprBinary _ OpConcat l r) = isEncodingValue l && isEncodingValue r
    isEncodingValue _ = False

    isLiteralValue (ExprLit _ _) = True
    isLiteralValue _ = False

    isEncodingName (Ident _ name) = T.toLower name == "encoding"

    directiveName (Ident _ name) = name

    bodyBranch dirs =
      -- Semicolon or close tag (e.g. declare(strict_types=1);)
      (statementTerminator *> pure (\sp -> StmtDeclare sp dirs Nothing))
      -- Alternative syntax (declare(...): ... enddeclare;)
      <|> (do
        rejectStrictTypesBody dirs
        _ <- colon
        stmts <- parseAltBody
        keyword_ "enddeclare"
        _ <- statementTerminator
        pure (\sp -> StmtDeclare sp dirs (Just stmts)))
      -- Brace block (declare(...) { ... })
      <|> (do
        rejectStrictTypesBody dirs
        stmts <- braces parseMixedBody
        pure (\sp -> StmtDeclare sp dirs (Just stmts)))
      -- Single statement (declare(...) stmt)
      <|> (do
        rejectStrictTypesBody dirs
        s <- parseStmt
        pure (\sp -> StmtDeclare sp dirs (Just [s])))

    rejectStrictTypesBody dirs =
      when (any isStrictTypesDirective dirs) $
        fail "strict_types declaration must not use block mode"

    isStrictTypesDirective (DeclareDirective _ name _) = isStrictTypesName name

    isEncodingDirective (DeclareDirective _ name _) = isEncodingName name

    isStrictTypesName (Ident _ name) = T.toLower name == "strict_types"

    isStrictTypesValue (ExprLit _ (LitInt _ value _)) = value == 0 || value == 1
    isStrictTypesValue _ = False

-- | Goto statement: goto label;
parseGoto :: Parser (Stmt Span)
parseGoto = withSpan $ do
  keyword_ "goto"
  lbl <- identifier
  _ <- statementTerminator
  Flow.recordGoto lbl
  pure (\sp -> StmtGoto sp lbl)

-- | Label statement: label:
parseLabel :: Parser (Stmt Span)
parseLabel = withSpan $ M.try $ do
  lbl <- identifier
  _ <- lexeme (C.char ':' <* M.notFollowedBy (C.char ':'))
  Flow.recordLabel lbl
  pure (\sp -> StmtLabel sp lbl)

-- | Unset statement: unset($a, $b['k']);
parseUnset :: Parser (Stmt Span)
parseUnset = withSpan $ do
  keyword_ "unset"
  targets <- parens (parseGroupedExprDeferred `M.sepEndBy1` comma)
  unless (all isWritableGrouped targets) $
    fail "Cannot unset a non-writable expression"
  when (any (isThisVar . peExpr) targets) $
    fail "Cannot unset $this"
  _ <- statementTerminator
  pure (\sp -> StmtUnset sp (map peExpr targets))

-- | Halt compilation and capture the remainder of the file as payload.
parseHaltCompiler :: Parser (Stmt Span)
parseHaltCompiler = withSpan $ do
  keyword_ "__halt_compiler"
  _ <- symbol "("
  _ <- symbol ")"
  _ <- C.char ';'
  payload <- M.takeRest
  pure (\sp -> StmtHaltCompiler sp payload)

-- | Expression statement (expr ;).
parseExprStmt :: Parser (Stmt Span)
parseExprStmt = withSpan $ do
  expr <- parseExpr
  _ <- statementTerminator
  pure (\sp -> StmtExpr sp expr)

-- | Empty statement (;).
parseEmptyStmt :: Parser (Stmt Span)
parseEmptyStmt = withSpan $ do
  _ <- semi
  pure (\sp -> StmtEmpty sp)

-- | Block statement { ... }.
parseBlock :: Parser (Stmt Span)
parseBlock = withSpan $ do
  stmts <- braces parseMixedBody
  pure (\sp -> StmtBlock sp stmts)

-- | Echo statement.
parseEcho :: Parser (Stmt Span)
parseEcho = withSpan $ do
  keyword_ "echo"
  exprs <- parseExpr `M.sepBy1` comma
  _ <- statementTerminator
  pure (\sp -> StmtEcho sp exprs)

-- | Global statement.
parseGlobal :: Parser (Stmt Span)
parseGlobal = withSpan $ do
  keyword_ "global"
  vars <- parseExpr `M.sepBy1` comma
  when (any isThisGlobal vars) $
    fail "Cannot use $this as global variable"
  _ <- statementTerminator
  pure (\sp -> StmtGlobal sp vars)
  where
    isThisGlobal = \case
      ExprVar _ (SimpleVar _ vn) -> isThisVarName vn
      ExprVar _ (DynamicVar _ (ExprLit _ (LitString _ name _))) -> name == "this"
      _ -> False

-- | Static variable declaration in function: static $a = 1, $b;
parseStaticStmt :: Parser (Stmt Span)
parseStaticStmt = withSpan $ M.try $ do
  keyword_ "static"
  items <- parseStaticItem `M.sepBy1` comma
  _ <- statementTerminator
  pure (\sp -> StmtStatic sp items)
  where
    parseStaticItem = do
      var <- variableName
      when (isThisVarName var) $
        fail "Cannot use $this as static variable"
      mDef <- optional (symbol "=" *> parseExpr)
      pure (var, mDef)

-- | Break statement.
parseBreak :: Parser (Stmt Span)
parseBreak = parseLoopTransfer "break" StmtBreak

-- | Continue statement.
parseContinue :: Parser (Stmt Span)
parseContinue = parseLoopTransfer "continue" StmtContinue

parseLoopTransfer :: T.Text -> (Span -> Maybe (Expr Span) -> Stmt Span) -> Parser (Stmt Span)
parseLoopTransfer op stmt = withSpan $ do
  offset <- M.getOffset
  keyword_ op
  mNum <- optional parseExpr
  _ <- statementTerminator
  Flow.checkLoopTransfer offset (T.unpack op) mNum
  pure (\sp -> stmt sp mNum)

-- | Return statement.
parseReturn :: Parser (Stmt Span)
parseReturn = withSpan $ do
  keyword_ "return"
  mExpr <- optional parseExpr
  _ <- statementTerminator
  pure (\sp -> StmtReturn sp mExpr)

-- | Throw statement.
parseThrowStmt :: Parser (Stmt Span)
parseThrowStmt = withSpan $ do
  keyword_ "throw"
  expr <- parseExpr
  _ <- statementTerminator
  pure (\sp -> StmtThrowStmt sp expr)

-- | If statement (supports if (...) ... elseif (...) ... else ...),
-- including the alternative (colon/keyword) syntax.
parseIf :: Parser (Stmt Span)
parseIf = withSpan $ do
  keyword_ "if"
  cond <- parens parseExpr
  altBranch cond <|> braceBranch cond
  where
    -- if (c): ... elseif (c2): ... else: ... endif;
    altBranch cond = do
      _ <- colon
      thens <- parseAltBody
      elifs <- M.many parseAltElseIf
      mElse <- optional parseAltElse
      keyword_ "endif"
      _ <- statementTerminator
      pure (\sp -> StmtIf sp cond thens elifs mElse)
    -- if (c) ... elseif (c2) ... else ...
    braceBranch cond = do
      thenStmts <- parseStmtBody
      elifs <- M.many parseElseIf
      mElse <- optional parseElse
      pure (\sp -> StmtIf sp cond thenStmts elifs mElse)

    parseElseIf = do
      keyword_ "elseif" <|> M.try (keyword_ "else" *> keyword_ "if")
      c <- parens parseExpr
      body <- parseStmtBody
      pure (c, body)

    parseElse = do
      keyword_ "else"
      parseStmtBody

    parseAltElseIf = do
      keyword_ "elseif"
      c <- parens parseExpr
      _ <- colon
      body <- parseAltBody
      pure (c, body)

    parseAltElse = do
      keyword_ "else"
      _ <- colon
      parseAltBody

    parseStmtBody =
      (braces parseMixedBody)
      <|> ((\s -> [s]) <$> parseStmt)

-- | Body of an alternative-syntax control structure. It ends just before
-- the terminator keyword (endif/endwhile/...).
parseAltBody :: Parser [Stmt Span]
parseAltBody = parseMixedBody

-- | While loop, including the alternative (colon/keyword) syntax.
parseWhile :: Parser (Stmt Span)
parseWhile = withSpan $ do
  keyword_ "while"
  cond <- parens parseExpr
  Flow.withLoop (altBranch cond <|> braceBranch cond)
  where
    altBranch cond = do
      _ <- colon
      body <- parseAltBody
      keyword_ "endwhile"
      _ <- statementTerminator
      pure (\sp -> StmtWhile sp cond body)
    braceBranch cond = do
      body <- (braces parseMixedBody) <|> ((\s -> [s]) <$> parseStmt)
      pure (\sp -> StmtWhile sp cond body)

-- | Do-While loop.
parseDoWhile :: Parser (Stmt Span)
parseDoWhile = withSpan $ do
  keyword_ "do"
  body <- Flow.withLoop (braces parseMixedBody <|> ((\s -> [s]) <$> parseStmt))
  keyword_ "while"
  cond <- parens parseExpr
  _ <- semi
  pure (\sp -> StmtDoWhile sp body cond)

-- | For loop, including the alternative (colon/keyword) syntax.
parseFor :: Parser (Stmt Span)
parseFor = withSpan $ do
  keyword_ "for"
  _ <- symbol "("
  inits <- parseExpr `M.sepBy` comma
  _ <- semi
  conds <- parseExpr `M.sepBy` comma
  _ <- semi
  incrs <- parseExpr `M.sepBy` comma
  _ <- symbol ")"
  Flow.withLoop (altBranch inits conds incrs <|> braceBranch inits conds incrs)
  where
    altBranch inits conds incrs = do
      _ <- colon
      body <- parseAltBody
      keyword_ "endfor"
      _ <- statementTerminator
      pure (\sp -> StmtFor sp inits conds incrs body)
    braceBranch inits conds incrs = do
      body <- (braces parseMixedBody) <|> ((\s -> [s]) <$> parseStmt)
      pure (\sp -> StmtFor sp inits conds incrs body)

-- | Foreach loop, including the alternative (colon/keyword) syntax.
parseForeach :: Parser (Stmt Span)
parseForeach = withSpan $ do
  keyword_ "foreach"
  _ <- symbol "("
  arr <- parseExpr
  keyword_ "as"
  hasLeadingRef <- (True <$ symbol "&") <|> pure False
  (mKey, val, byRef) <- if hasLeadingRef
    then do
      v <- parseGroupedExprDeferred
      pure (Nothing, v, True)
    else do
      mListVal <- optional (M.try (parseListTargetWith parseGroupedExprDeferred <* M.notFollowedBy (symbol "=>")))
      case mListVal of
        Just listVal -> pure (Nothing, ParsedExpr Bare listVal, False)
        Nothing -> do
          kOrV <- parseGroupedExprDeferred
          isArrow <- (True <$ symbol "=>") <|> pure False
          if isArrow
            then do
              byRef <- (True <$ symbol "&") <|> pure False
              v <- if byRef
                then parseGroupedExprDeferred
                else (ParsedExpr Bare <$> parseListTargetWith parseGroupedExprDeferred) <|> parseGroupedExprDeferred
              pure (Just kOrV, v, byRef)
            else pure (Nothing, kOrV, False)
  let mKeyExpr = peExpr <$> mKey
      valExpr = peExpr val
  when (hasEmptyDestructure valExpr || maybe False hasEmptyDestructure mKeyExpr) $
    fail "Cannot use empty list"
  -- The key and a by-reference value bind to single unparenthesized variables;
  -- a by-value value may also destructure. None may be a nullsafe chain.
  unless (maybe True isWritableGrouped mKey && validForeachValue byRef val) $
    fail "Cannot assign foreach target to a non-writable expression"
  when (maybe False isThisVar mKeyExpr || assignsToThis valExpr) $
    fail "Cannot re-assign $this"
  _ <- symbol ")"
  Flow.withLoop (altBranch arr mKeyExpr valExpr byRef <|> braceBranch arr mKeyExpr valExpr byRef)
  where
    validForeachValue True v  = isWritableGrouped v
    validForeachValue False v = case v of
      ParsedExpr Bare e@(ExprList {}) -> isListAssignable e
      _                               -> isAssignableGrouped v
    altBranch arr mKey val byRef = do
      _ <- colon
      body <- parseAltBody
      keyword_ "endforeach"
      _ <- statementTerminator
      pure (\sp -> StmtForeach sp arr mKey val byRef body)
    braceBranch arr mKey val byRef = do
      body <- (braces parseMixedBody) <|> ((\s -> [s]) <$> parseStmt)
      pure (\sp -> StmtForeach sp arr mKey val byRef body)

-- | Switch statement, including the alternative (colon/keyword) syntax.
parseSwitch :: Parser (Stmt Span)
parseSwitch = withSpan $ do
  keyword_ "switch"
  expr <- parens parseExpr
  Flow.withLoop (braceBranch expr <|> altBranch expr)
  where
    braceBranch expr = do
      cases <- braces (M.many parseSwitchCase)
      checkSingleDefault cases
      pure (\sp -> StmtSwitch sp expr cases)
    altBranch expr = do
      _ <- colon
      cases <- concat <$> M.many ((\c -> [c]) <$> parseSwitchCaseWith parseAltBody)
      keyword_ "endswitch"
      _ <- statementTerminator
      checkSingleDefault cases
      pure (\sp -> StmtSwitch sp expr cases)

    checkSingleDefault cases =
      when (length [() | SwitchDefault {} <- cases] > 1) $
        fail "Switch statements may only contain one default clause"

parseSwitchCase :: Parser (SwitchCase Span)
parseSwitchCase = parseSwitchCaseWith parseMixedBody

parseSwitchCaseWith :: Parser [Stmt Span] -> Parser (SwitchCase Span)
parseSwitchCaseWith parseBody = parseDefault <|> parseCase
  where
    parseDefault = withSpan $ do
      keyword_ "default"
      _ <- colon <|> semi
      stmts <- parseBody
      pure (\sp -> SwitchDefault sp stmts)

    parseCase = withSpan $ do
      keyword_ "case"
      expr <- parseExpr
      _ <- colon <|> semi
      stmts <- parseBody
      pure (\sp -> SwitchCase sp expr stmts)

-- | Try-Catch-Finally (supports non-capturing catch). PHP requires at least one
-- @catch@ clause or a @finally@ block.
parseTry :: Parser (Stmt Span)
parseTry = withSpan $ do
  keyword_ "try"
  body <- braces parseMixedBody
  catches <- M.many parseCatch
  mFinally <- optional (keyword "finally" *> braces parseMixedBody)
  when (null catches && isNothing mFinally) $
    fail "cannot use try without catch or finally"
  pure (\sp -> StmtTry sp body catches mFinally)
  where
    parseCatch = withSpan $ do
      keyword_ "catch"
      _ <- symbol "("
      types <- qualifiedName `M.sepBy1` symbol "|"
      mVar <- optional variableName
      when (maybe False isThisVarName mVar) $
        fail "Cannot re-assign $this"
      _ <- symbol ")"
      catBody <- braces parseMixedBody
      pure (\sp -> CatchClause sp types mVar catBody)

-- | Namespace declaration (bracketed or unbracketed).
parseNamespace :: Parser (Stmt Span)
parseNamespace = withSpan $ do
  (mName, form) <- M.try $ do
    keyword_ "namespace"
    mName <- optional parseNamespaceName
    case mName of
      Nothing -> do
        _ <- lookAhead (symbol "{")
        pure (Nothing, BracketedNamespace)
      Just _ -> do
        form <- (BracketedNamespace <$ lookAhead (symbol "{")) <|> (UnbracketedNamespace <$ semi)
        pure (mName, form)
  enterNamespace form
  let namespaceText = case mName of
        Just (QualifiedName _ _ parts) | not (null parts) -> Just (T.intercalate "\\" parts)
        _ -> Nothing
  case form of
    BracketedNamespace -> do
      previousNamespace <- getCurrentNamespace
      setCurrentNamespace namespaceText
      stmts <- braces (parseMixedBodyWith parseStmtWithConst)
      setCurrentNamespace previousNamespace
      pure (\sp -> StmtNamespace sp mName (Just stmts))
    UnbracketedNamespace -> do
      setCurrentNamespace namespaceText
      pure (\sp -> StmtNamespace sp mName Nothing)
  where
    parseNamespaceName = M.try $ do
      qn@(QualifiedName _ kind _) <- namespaceName
      case kind of
        NameUnqualified -> pure qn
        NameQualified -> pure qn
        _ -> M.empty

-- | Use imports (standard, grouped, function, const).
parseUse :: Parser (Stmt Span)
parseUse = M.try parseGroupUse <|> parseNormalUse
  where
    parseUseType =
      (UseFunction <$ keyword "function")
      <|> (UseConst <$ keyword "const")
      <|> pure UseNormal

    parseNormalUse = withSpan $ M.try $ do
      keyword_ "use"
      ut <- parseUseType
      clauses <- parseUseClause `M.sepBy1` comma
      _ <- semi
      pure (\sp -> StmtUse sp ut clauses)

    parseGroupUse = withSpan $ do
      keyword_ "use"
      ut <- parseUseType
      prefix <- qualifiedName
      _ <- symbol "\\"
      clauses <- braces (parseGroupUseClause `M.sepEndBy1` comma)
      _ <- semi
      pure (\sp -> StmtGroupUse sp ut prefix clauses)

    parseClauseType =
      (Just UseFunction <$ keyword "function")
      <|> (Just UseConst <$ keyword "const")
      <|> pure Nothing

    parseUseClause = parseUseClauseWith (pure Nothing)

    parseGroupUseClause = parseUseClauseWith parseClauseType

    parseUseClauseWith typeParser = withSpan $ do
      mType <- typeParser
      qn <- qualifiedName
      mAlias <- optional (keyword "as" *> identifier)
      pure (\sp -> UseClause sp qn mAlias mType)



-- | Visibility & Asymmetric visibility (PHP 8.4/8.5).
parseVisibility :: Parser Visibility
parseVisibility =
  (Public <$ keyword "public")
  <|> (Protected <$ keyword "protected")
  <|> (Private <$ keyword "private")

-- | Asymmetric write visibility e.g. private(set), protected(set).
-- PHP lexes these as single case-insensitive tokens without internal whitespace.
parseAsymmetricWriteVis :: Parser Visibility
parseAsymmetricWriteVis = lexeme $ M.try $
  (Public <$ C.string' "public(set)")
  <|> (Protected <$ C.string' "protected(set)")
  <|> (Private <$ C.string' "private(set)")

data ModifierPresence = ModifierAbsent | ModifierSeen

data ModifierProblem
  = DuplicateModifier String
  | ConflictingModifiers String String

registerModifierProblem :: ModifierProblem -> Parser ()
registerModifierProblem (DuplicateModifier what) =
  modifierError ("Multiple " <> what <> " modifiers are not allowed")
registerModifierProblem (ConflictingModifiers this that) =
  modifierError ("Cannot combine the " <> this <> " and " <> that <> " modifiers")

modifierSeen :: ModifierPresence -> Bool
modifierSeen ModifierAbsent = False
modifierSeen ModifierSeen = True

repeatedModifier :: String -> ModifierPresence -> [ModifierProblem]
repeatedModifier what presence = [DuplicateModifier what | modifierSeen presence]

repeatedVisibility :: Maybe Visibility -> [ModifierProblem]
repeatedVisibility vis = [DuplicateModifier "access type" | isJust vis]

modifierConflict :: String -> String -> ModifierPresence -> [ModifierProblem]
modifierConflict this that presence = [ConflictingModifiers this that | modifierSeen presence]

collectModifiers
  :: Parser token
  -> (token -> history -> (history, [ModifierProblem]))
  -> history
  -> Parser history
collectModifiers tokenParser step = loop
  where
    loop history =
      (do
        token <- tokenParser
        let (next, problems) = step token history
        mapM_ registerModifierProblem problems
        loop next)
      <|> pure history

modifierError :: String -> Parser ()
modifierError = M.registerFancyFailure . S.singleton . M.ErrorFail

-- | Returns True if the first visibility is strictly weaker than the second.
-- In PHP 8.4 asymmetric visibility, read visibility cannot be weaker than write visibility.
-- Ordering from weakest to strongest: Private < Protected < Public.
isWeakerVisibility :: Visibility -> Visibility -> Bool
isWeakerVisibility Private Protected = True
isWeakerVisibility Private Public    = True
isWeakerVisibility Protected Public  = True
isWeakerVisibility _ _               = False

checkVisibilityOrdering :: Maybe Visibility -> Maybe Visibility -> Parser ()
checkVisibilityOrdering (Just v) (Just wv)
  | isWeakerVisibility v wv =
      modifierError "Visibility of property must not be weaker than set visibility"
checkVisibilityOrdering _ _ = pure ()

data PropertyModifierToken
  = PropertyWriteVisibility Visibility
  | PropertyReadVisibility Visibility
  | PropertyStatic
  | PropertyReadonly
  | PropertyFinal
  | PropertyAbstract

data PropertyModifierHistory = PropertyModifierHistory
  (Maybe Visibility) (Maybe Visibility) ModifierPresence ModifierPresence ModifierPresence ModifierPresence

stepPropertyModifier
  :: PropertyModifierToken -> PropertyModifierHistory
  -> (PropertyModifierHistory, [ModifierProblem])
stepPropertyModifier token (PropertyModifierHistory vis wVis stat ro fin absMod) = case token of
  PropertyWriteVisibility v ->
    (PropertyModifierHistory vis (Just v) stat ro fin absMod,
     repeatedVisibility wVis)
  PropertyReadVisibility v ->
    (PropertyModifierHistory (Just v) wVis stat ro fin absMod,
     repeatedVisibility vis)
  PropertyStatic ->
    (PropertyModifierHistory vis wVis ModifierSeen ro fin absMod,
     repeatedModifier "static" stat ++ modifierConflict "static" "readonly" ro)
  PropertyReadonly ->
    (PropertyModifierHistory vis wVis stat ModifierSeen fin absMod,
     repeatedModifier "readonly" ro ++ modifierConflict "static" "readonly" stat)
  PropertyFinal ->
    (PropertyModifierHistory vis wVis stat ro ModifierSeen absMod,
     repeatedModifier "final" fin)
  PropertyAbstract ->
    (PropertyModifierHistory vis wVis stat ro fin ModifierSeen,
     repeatedModifier "abstract" absMod)

-- | Property modifiers (can be in any order: public, private(set), readonly, static, final, abstract),
-- or the legacy @var@ on its own.
-- Note: @var@ is an alias for @public@ visibility, but PHP's grammar takes it
-- as the whole modifier list, so it cannot be combined with any other modifier
-- in either order.
-- At least one modifier is required: PHP has no modifierless property, so a
-- bare @$x = 1;@ in a class or trait body is a syntax error, not a property.
parsePropertyModifier :: Parser PropertyModifier
parsePropertyModifier =
  (PropertyModifier (Just Public) Nothing False False False False <$ keyword_ "var")
  <|> modifierList
  where
    modifierList = do
      PropertyModifierHistory vis wVis stat ro fin absMod <- collectModifiers token stepPropertyModifier
        (PropertyModifierHistory Nothing Nothing ModifierAbsent ModifierAbsent ModifierAbsent ModifierAbsent)
      let modif = PropertyModifier vis wVis (modifierSeen stat) (modifierSeen ro) (modifierSeen fin) (modifierSeen absMod)
      when (modif == PropertyModifier Nothing Nothing False False False False) M.empty
      checkVisibilityOrdering vis wVis
      pure modif
    token =
      (PropertyWriteVisibility <$> parseAsymmetricWriteVis)
      <|> (PropertyReadVisibility <$> parseVisibility)
      <|> (PropertyStatic <$ keyword_ "static")
      <|> (PropertyReadonly <$ keyword_ "readonly")
      <|> (PropertyFinal <$ keyword_ "final")
      <|> (PropertyAbstract <$ keyword_ "abstract")

data MethodModifierToken
  = MethodReadVisibility Visibility
  | MethodStatic
  | MethodFinal
  | MethodAbstract

data MethodModifierHistory = MethodModifierHistory
  (Maybe Visibility) ModifierPresence ModifierPresence ModifierPresence

stepMethodModifier
  :: MethodModifierToken -> MethodModifierHistory
  -> (MethodModifierHistory, [ModifierProblem])
stepMethodModifier token (MethodModifierHistory vis stat fin absMod) = case token of
  MethodReadVisibility v ->
    (MethodModifierHistory (Just v) stat fin absMod,
     repeatedVisibility vis)
  MethodStatic ->
    (MethodModifierHistory vis ModifierSeen fin absMod,
     repeatedModifier "static" stat)
  MethodFinal ->
    (MethodModifierHistory vis stat ModifierSeen absMod,
     repeatedModifier "final" fin ++ modifierConflict "final" "abstract" absMod)
  MethodAbstract ->
    (MethodModifierHistory vis stat fin ModifierSeen,
     repeatedModifier "abstract" absMod ++ modifierConflict "final" "abstract" fin)

-- | Method modifiers.
parseMethodModifier :: Parser MethodModifier
parseMethodModifier = do
  MethodModifierHistory vis stat fin absMod <- collectModifiers token stepMethodModifier
    (MethodModifierHistory Nothing ModifierAbsent ModifierAbsent ModifierAbsent)
  pure (MethodModifier vis (modifierSeen stat) (modifierSeen fin) (modifierSeen absMod))
  where
    token =
      (MethodReadVisibility <$> parseVisibility)
      <|> (MethodStatic <$ keyword_ "static")
      <|> (MethodFinal <$ keyword_ "final")
      <|> (MethodAbstract <$ keyword_ "abstract")

data ClassModifierToken
  = ClassFinal
  | ClassAbstract
  | ClassReadonly

data ClassModifierHistory = ClassModifierHistory
  ModifierPresence ModifierPresence ModifierPresence

stepClassModifier
  :: ClassModifierToken -> ClassModifierHistory
  -> (ClassModifierHistory, [ModifierProblem])
stepClassModifier token (ClassModifierHistory fin absMod ro) = case token of
  ClassFinal ->
    (ClassModifierHistory ModifierSeen absMod ro,
     repeatedModifier "final" fin ++ modifierConflict "final" "abstract" absMod)
  ClassAbstract ->
    (ClassModifierHistory fin ModifierSeen ro,
     repeatedModifier "abstract" absMod ++ modifierConflict "final" "abstract" fin)
  ClassReadonly ->
    (ClassModifierHistory fin absMod ModifierSeen,
     repeatedModifier "readonly" ro)

-- | Class modifiers.
parseClassModifier :: Parser ClassModifier
parseClassModifier = do
  ClassModifierHistory fin absMod ro <- collectModifiers token stepClassModifier
    (ClassModifierHistory ModifierAbsent ModifierAbsent ModifierAbsent)
  pure (ClassModifier (modifierSeen fin) (modifierSeen absMod) (modifierSeen ro))
  where
    token =
      (ClassFinal <$ keyword_ "final")
      <|> (ClassAbstract <$ keyword_ "abstract")
      <|> (ClassReadonly <$ keyword_ "readonly")

data ConstModifierToken
  = ConstReadVisibility Visibility
  | ConstFinal

data ConstModifierHistory = ConstModifierHistory
  (Maybe Visibility) ModifierPresence

stepConstModifier
  :: ConstModifierToken -> ConstModifierHistory
  -> (ConstModifierHistory, [ModifierProblem])
stepConstModifier token (ConstModifierHistory vis fin) = case token of
  ConstReadVisibility v ->
    (ConstModifierHistory (Just v) fin,
     repeatedVisibility vis)
  ConstFinal ->
    (ConstModifierHistory vis ModifierSeen,
     repeatedModifier "final" fin)

-- | Class constant modifiers (visibility and final in any order).
parseConstModifier :: Parser (Maybe Visibility, Bool)
parseConstModifier = do
  ConstModifierHistory vis fin <- collectModifiers token stepConstModifier
    (ConstModifierHistory Nothing ModifierAbsent)
  pure (vis, modifierSeen fin)
  where
    token =
      (ConstReadVisibility <$> parseVisibility)
      <|> (ConstFinal <$ keyword_ "final")

-- | Constant item: name and initial value expression.
parseConstItemWith :: Parser (Ident Span) -> Parser (Ident Span, Expr Span)
parseConstItemWith parseName = do
  name <- parseName
  _ <- symbol "="
  val <- parseExpr
  pure (name, val)

-- | Class constant item. Member-initializer checks inside the initializer are
-- deferred until the enclosing expression has been pruned, just like parameter
-- default checks.
parseClassConstItemWith :: Parser (Ident Span) -> Parser (Ident Span, Expr Span)
parseClassConstItemWith parseName = do
  name <- parseName
  _ <- symbol "="
  val <- withSuppressedParamDefaultCheck parseExpr
  pure (name, val)

-- | Class member constant declaration (supports visibility, final, and typed constants PHP 8.3).
parseConstDecl :: Parser (ConstDecl Span)
parseConstDecl = withSpan $ do
  (attrs, vis, isFinal) <- M.try $ do
    attrs <- parseAttributes
    (vis, isFinal) <- parseConstModifier
    keyword_ "const"
    pure (attrs, vis, isFinal)
  mType <- optional (M.try (parseType <* lookAhead classConstantIdentifier))
  case mType of
    Just typ | Just bad <- disallowedConstantType typ ->
      modifierError ("Class constant cannot have type " <> T.unpack bad)
    _ -> pure ()
  items <- parseClassConstItemWith classConstantIdentifier `M.sepBy1` comma
  _ <- semi
  pure (\sp -> ConstDecl sp attrs vis isFinal mType items)

-- | Whether an initializer contains a @new@ expression outside any closure
-- body. PHP permits @new@ in global constant initializers but not in class,
-- interface, trait or enum constants. 'queryExpr' stops at the first
-- non-'mempty' node, so a closure answers @Just (Any False)@ to leave its
-- body (a separate scope) unvisited.
containsNew :: Expr a -> Bool
containsNew = maybe False getAny . queryExpr (\case
  ExprNew {}             -> Just (Any True)
  ExprNewAnonClass {}    -> Just (Any True)
  ExprClosure {}         -> Just (Any False)
  ExprArrowFunction {}   -> Just (Any False)
  _                      -> Nothing)

-- | Whether an initializer holds a non-@static@ closure outside any nested
-- closure body. PHP permits closures in constant expressions only in their
-- @static@ form ("Closures in constant expressions must be static"). A static
-- closure answers @Just (Any False)@, so its body (a separate scope) is left
-- unvisited, exactly as 'containsNew' treats it.
containsNonStaticClosure :: MagicContext -> Expr Span -> Bool
containsNonStaticClosure ctx expr
  | not (hasClosureSyntax expr) = False
  | otherwise = getAny (go (pruneFoldedConstantBranches ctx expr))
  where
    -- Members and methods of an anonymous class are validated with their own
    -- declaring contexts; constructor arguments and attributes stay in this
    -- expression's scope.
    go = \case
      ExprClosure _ _ _ isStatic _ _ _ _ -> Any (not isStatic)
      ExprArrowFunction {}               -> Any False
      ExprNewAnonClass _ attrs _ args _ _ _ ->
        foldMap go (attributeArgs attrs)
          <> foldMap (\(Arg _ _ argExpr _) -> go argExpr) args
      e -> exprChildren go (const (Any False)) e
    attributeArgs = concatMap (\(AttributeGroup _ attrs) ->
      concatMap (\(Attribute _ _ args) -> map (\(Arg _ _ argExpr _) -> argExpr) args) attrs)

-- | Cheap syntactic check for the only constructs that can carry a deferred
-- closure diagnostic: closures, arrow functions and anonymous classes. Avoids
-- constant-branch pruning and constant evaluation for ordinary expressions.
hasClosureSyntax :: Expr Span -> Bool
hasClosureSyntax = getAny . queryExpr (\case
  ExprClosure {}       -> Any True
  ExprArrowFunction {} -> Any True
  ExprNewAnonClass {}  -> Any True
  _                    -> mempty)

-- | Declaration context that decides the value of contextual magic constants
-- (@__CLASS__@, @__TRAIT__@, @__FUNCTION__@, @__METHOD__@). A 'Nothing' field
-- leaves the constant unknown, so folding stays conservative.
data MagicContext = MagicContext
  { magicNamespace   :: !(Maybe T.Text)
  , magicClass       :: !(Maybe T.Text)
  , magicTrait       :: !(Maybe T.Text)
  , magicFunction    :: !(Maybe T.Text)
  , magicMethod      :: !(Maybe T.Text)
  , magicClosureName :: !T.Text
  } deriving (Eq, Show)

emptyMagicContext :: MagicContext
emptyMagicContext = MagicContext Nothing Nothing Nothing Nothing Nothing "{closure}"

-- | PHP prefixes the namespace to function, class and trait names, but a
-- method's @__FUNCTION__@ stays the bare method name.
qualifyMagicName :: Maybe T.Text -> T.Text -> T.Text
qualifyMagicName namespace name = case namespace of
  Just prefix | not (T.null prefix) -> prefix <> "\\" <> name
  _ -> name

-- | Context inside a closure or arrow function: both magic names are the
-- closure's name while the enclosing class and namespace stay in force.
closureMagicContext :: MagicContext -> MagicContext
closureMagicContext ctx = ctx
  { magicFunction = Just (magicClosureName ctx)
  , magicMethod = Just (magicClosureName ctx)
  }

-- | PHP 8.2/8.3 name a closure @{closure}@; PHP 8.4/8.5 add the source
-- location. The parser accepts the union of the supported versions, so
-- validation tries both naming conventions.
closureNamingCandidates :: [T.Text]
closureNamingCandidates = ["{closure}", "{closure:0:0}"]

-- | Remove branches that PHP evaluates away while validating a constant
-- expression. PHP folds literal operands of short-circuit operators,
-- ternaries and null-coalescing before it rejects non-static closures in the
-- surviving expression, so @false && function () {}@ is valid PHP.
pruneFoldedConstantBranches :: MagicContext -> Expr Span -> Expr Span
pruneFoldedConstantBranches ctx = pruneExpr ctx
  where
    -- Nested closures and arrow functions have their own @__FUNCTION__@ and
    -- @__METHOD__@ values; switch context before descending into them. Other
    -- expressions stay in the enclosing declaration's context.
    pruneExpr current expr = case expr of
      ExprNewAnonClass {} ->
        -- Members and methods declare their own magic-constant scope; leave
        -- those comparisons for the per-declaration validation pass.
        let memberCtx = current
              { magicClass = Nothing
              , magicTrait = Nothing
              , magicFunction = Nothing
              , magicMethod = Nothing
              }
        in prune current (transformExprChildren (pruneExpr memberCtx) expr)
      _ ->
        let childCtx = case expr of
              ExprClosure {} -> closureMagicContext current
              ExprArrowFunction {} -> closureMagicContext current
              _ -> current
        in prune current (transformExprChildren (pruneExpr childCtx) expr)

    prune current expr = case expr of
      ExprBinary a op left right
        | op == OpBoolAnd || op == OpLogicalAnd ->
            case constTruthy current left of
              Just False -> boolLit a False
              Just True  -> foldBoolRight current a op left right
              Nothing    -> expr
        | op == OpBoolOr || op == OpLogicalOr ->
            case constTruthy current left of
              Just True  -> boolLit a True
              Just False -> foldBoolRight current a op left right
              Nothing    -> expr
      ExprTernary _ cond Nothing falseBranch ->
        case constTruthy current cond of
          Just True  -> cond
          Just False -> falseBranch
          Nothing    -> expr
      ExprTernary _ cond (Just trueBranch) falseBranch ->
        case constTruthy current cond of
          Just True  -> trueBranch
          Just False -> falseBranch
          Nothing    -> expr
      ExprNullCoalesce _ left right ->
        case constIsNull current left of
          Just True  -> right
          Just False -> left
          Nothing    -> expr
      _ -> expr

    foldBoolRight current a op left right = case constTruthy current right of
      Just b -> boolLit a b
      Nothing -> ExprBinary a op left right

    boolLit a b = ExprLit a (LitBool a b)

data UnknownPath
  = UnknownFilePath
  | UnknownDirectoryPath
  deriving (Eq, Show)

-- | A scalar value produced by folding a constant expression.
data ConstScalar
  = CSInt !Integer
  | CSFloat !Double
  | CSString !BS.ByteString
  | CSBool !Bool
  | CSNull
  | CSUnknownPath !UnknownPath
  | CSArray ![(ArrayKey, ConstScalar)]
  deriving (Eq, Show)

data ArrayKey
  = ArrayKeyInt !Integer
  | ArrayKeyString !BS.ByteString
  deriving (Eq, Show)

scalarTruthy :: ConstScalar -> Bool
scalarTruthy = \case
  CSInt n -> n /= 0
  CSFloat d -> d /= 0
  CSString s -> not (BS.null s) && s /= BS.singleton 48
  CSBool b -> b
  CSNull -> False
  CSUnknownPath _ -> True
  CSArray entries -> not (null entries)

literalScalar :: Literal a -> Maybe ConstScalar
literalScalar = \case
  LitBool _ b -> Just (CSBool b)
  LitNull _ -> Just CSNull
  LitInt _ n _ -> Just (intScalar n)
  LitFloat _ d _ -> Just (CSFloat d)
  LitString _ s raw -> Just (CSString (literalStringBytes s raw))
  LitHeredoc _ _ content isNowdoc rawBody -> Just (CSString (heredocBytes content isNowdoc rawBody))
  LitInterpolated {} -> Nothing
  LitHeredocInterpolated {} -> Nothing

-- | Convert a PHP string literal to the bytes PHP uses for folding.
literalStringBytes :: T.Text -> T.Text -> BS.ByteString
literalStringBytes decoded raw =
  case T.uncons (stripBinaryPrefix raw) of
    Just ('\'', _) -> TE.encodeUtf8 decoded
    Just ('"', quoteContent) -> decodeStringEscapes (Just '"') (T.init quoteContent)
    _ -> TE.encodeUtf8 decoded

heredocBytes :: T.Text -> Bool -> T.Text -> BS.ByteString
heredocBytes decoded isNowdoc rawBody
  | isNowdoc = TE.encodeUtf8 (stripTrailingCarriageReturn decoded)
  | otherwise = decodeStringEscapes Nothing (stripTrailingCarriageReturn rawBody)

stripTrailingCarriageReturn :: T.Text -> T.Text
stripTrailingCarriageReturn text
  | T.isSuffixOf "\r" text = T.init text
  | otherwise = text

stripBinaryPrefix :: T.Text -> T.Text
stripBinaryPrefix text = case T.uncons text of
  Just (c, rest) | c == 'b' || c == 'B' -> rest
  _ -> text

-- | Decode PHP escape sequences to bytes rather than Unicode characters.
decodeStringEscapes :: Maybe Char -> T.Text -> BS.ByteString
decodeStringEscapes quote = BS.concat . go
  where
    go input = case T.uncons input of
      Nothing -> []
      Just ('\\', rest) ->
        let (body, remaining) = takeEscapeBody rest
        in decodeEscapeBody body : go remaining
      Just (c, rest) -> TE.encodeUtf8 (T.singleton c) : go rest

    takeEscapeBody input = case T.uncons input of
      Nothing -> (T.empty, T.empty)
      Just (c, rest)
        | isOctalDigit c ->
            let digits = T.take 2 (T.takeWhile isOctalDigit rest)
            in (T.cons c digits, T.drop (T.length digits) rest)
        | c == 'x' ->
            let digits = T.take 2 (T.takeWhile isHexDigit rest)
            in (T.cons c digits, T.drop (T.length digits) rest)
        | c == 'u' && T.isPrefixOf "{" rest ->
            let (digits, closing) = T.breakOn "}" (T.drop 1 rest)
            in if T.null closing
                 then (T.singleton c, rest)
                 else ("u{" <> digits <> "}", T.drop 1 closing)
        | otherwise -> (T.singleton c, rest)

    decodeEscapeBody body = case body of
      "n" -> BS.singleton 10
      "r" -> BS.singleton 13
      "t" -> BS.singleton 9
      "v" -> BS.singleton 11
      "e" -> BS.singleton 27
      "f" -> BS.singleton 12
      "\\" -> BS.singleton 92
      "$" -> BS.singleton 36
      _ | Just quoteChar <- quote, body == T.singleton quoteChar ->
            BS.singleton (fromIntegral (fromEnum quoteChar))
        | Just value <- bracedUnicodeValue body -> encodeCodePointUtf8 value
        | not (T.null body) && T.all isOctalDigit body ->
            BS.singleton (fromIntegral (numericEscape 8 body `mod` 256))
        | T.length body >= 2 && T.head body == 'x' && T.all isHexDigit (T.tail body) ->
            BS.singleton (fromIntegral (numericEscape 16 (T.tail body) `mod` 256))
        | otherwise -> TE.encodeUtf8 ("\\" <> body)

    bracedUnicodeValue body
      | T.length body >= 4
      , T.take 2 body == "u{"
      , T.last body == '}' = unicodeCodepoint (T.drop 2 (T.init body))
      | otherwise = Nothing

    unicodeCodepoint digits
      | T.null digits || T.length digits > 6 || not (T.all isHexDigit digits) = Nothing
      | value > 0x10FFFF = Nothing
      | otherwise = Just value
      where
        value = T.foldl' (\acc digit -> acc * 16 + digitToInt digit) 0 digits

    numericEscape base digits =
      T.foldl' (\acc digit -> acc * base + digitToInt digit) 0 digits

    isOctalDigit c = c >= '0' && c <= '7'

-- | Encode a Unicode code point as UTF-8 bytes, including the surrogate range
-- that PHP permits inside @\\u{...}@ escapes.
encodeCodePointUtf8 :: Int -> BS.ByteString
encodeCodePointUtf8 value
  | value < 0 = BS.empty
  | value <= 0x7F = BS.singleton (fromIntegral value)
  | value <= 0x7FF = BS.pack
      [ fromIntegral (0xC0 + value `div` 0x40)
      , fromIntegral (0x80 + value `mod` 0x40)
      ]
  | value <= 0xFFFF = BS.pack
      [ fromIntegral (0xE0 + value `div` 0x1000)
      , fromIntegral (0x80 + (value `div` 0x40) `mod` 0x40)
      , fromIntegral (0x80 + value `mod` 0x40)
      ]
  | value <= 0x10FFFF = BS.pack
      [ fromIntegral (0xF0 + value `div` 0x40000)
      , fromIntegral (0x80 + (value `div` 0x1000) `mod` 0x40)
      , fromIntegral (0x80 + (value `div` 0x40) `mod` 0x40)
      , fromIntegral (0x80 + value `mod` 0x40)
      ]
  | otherwise = BS.empty

-- | Fold compile-time scalar operators conservatively. Mixed types and
-- operations whose PHP result is not obvious are left unfolded.
constScalar :: MagicContext -> Expr Span -> Maybe ConstScalar
constScalar ctx = \case
  ExprLit _ lit -> literalScalar lit
  ExprConstFetch _ qn -> magicConstantScalar ctx qn
  ExprArray _ items -> CSArray <$> constArrayFromItems ctx items
  ExprCast _ cast e -> constScalar ctx e >>= castScalar cast
  ExprUnary _ OpBoolNot e -> CSBool . not <$> constTruthy ctx e
  ExprUnary _ op e -> constScalar ctx e >>= unaryScalar op
  ExprBinary _ op left right -> do
    l <- constScalar ctx left
    r <- constScalar ctx right
    binaryScalar op l r
  ExprArrayAccess _ base (Just indexExpr) -> constOffset ctx base indexExpr
  _ -> Nothing

magicConstantScalar :: MagicContext -> QualifiedName Span -> Maybe ConstScalar
magicConstantScalar ctx (QualifiedName sp NameUnqualified [name]) =
  case T.toLower name of
    "__line__" -> Just (CSInt (toInteger (posLine (spanStart sp))))
    "__file__" ->
      if isAbsolutePath path
        then Just (CSString (TE.encodeUtf8 (T.pack path)))
        else Just (CSUnknownPath UnknownFilePath)
    "__dir__" ->
      if isAbsolutePath path
        then Just (CSString (TE.encodeUtf8 (T.pack (directoryOf path))))
        else Just (CSUnknownPath UnknownDirectoryPath)
    "__class__" -> CSString . TE.encodeUtf8 <$> magicClass ctx
    "__trait__" -> CSString . TE.encodeUtf8 <$> magicTrait ctx
    "__function__" -> CSString . TE.encodeUtf8 <$> magicFunction ctx
    "__method__" -> CSString . TE.encodeUtf8 <$> magicMethod ctx
    _ -> Nothing
  where
    path = posFile (spanStart sp)
magicConstantScalar _ _ = Nothing

isAbsolutePath :: FilePath -> Bool
isAbsolutePath path = case path of
  ('/':_) -> True
  ('\\':_) -> True
  (drive:':' : separator : _) -> isAlpha drive && (separator == '/' || separator == '\\')
  _ -> False

directoryOf :: FilePath -> FilePath
directoryOf path =
  case break (\c -> c == '/' || c == '\\') (reverse path) of
    (_, "") -> "."
    (_, _ : remainder) -> if null remainder then "/" else reverse remainder

-- | Fold a constant array or string offset (`[false][0]`, `"0"[0]`).
constOffset :: MagicContext -> Expr Span -> Expr Span -> Maybe ConstScalar
constOffset ctx base indexExpr = do
  indexValue <- constScalar ctx indexExpr
  key <- arrayKeyFromScalar indexValue
  case base of
    ExprArray _ items -> do
      entries <- constArrayFromItems ctx items
      lookup key entries
    _ -> do
      baseValue <- constScalar ctx base
      case baseValue of
        CSArray entries -> lookup key entries
        CSString bytes -> case key of
          ArrayKeyInt value -> stringOffset (CSString bytes) value
          _ -> Nothing
        _ -> Nothing
  where
    stringOffset (CSString bytes) index
      | index >= 0 && index < toInteger (BS.length bytes) =
          Just (CSString (BS.singleton (BS.index bytes (fromInteger index))))
    stringOffset _ _ = Nothing

-- | Constant array entries in order, with later keys winning and spreads
-- unpacked as PHP does, for compile-time folding of array comparisons, union
-- and offsets.
constArrayFromItems :: MagicContext -> [ArrayItem Span] -> Maybe [(ArrayKey, ConstScalar)]
constArrayFromItems ctx = go Nothing []
  where
    go _ entries [] = Just entries
    go nextIndex entries (item : rest) = case item of
      ArrayItemEmpty _ -> Nothing
      ArrayItem _ _ value True _ -> do
        spreadEntries <- constScalar ctx value >>= \case
          CSArray es -> Just es
          _ -> Nothing
        let step (next, acc) (key, val) = case key of
              ArrayKeyInt _ ->
                let (index, next') = takeAutoKey next
                in (next', setEntry (ArrayKeyInt index) val acc)
              ArrayKeyString _ -> (next, setEntry key val acc)
            (nextIndex', entries') = foldl step (nextIndex, entries) spreadEntries
        go nextIndex' entries' rest
      ArrayItem _ _ _ False True -> Nothing
      ArrayItem _ (Just keyExpr) value False False -> do
        keyScalar <- constScalar ctx keyExpr
        key <- arrayKeyFromScalar keyScalar
        v <- constScalar ctx value
        let nextIndex' = case key of
              ArrayKeyInt n -> Just (maybe (n + 1) (max (n + 1)) nextIndex)
              ArrayKeyString _ -> nextIndex
        go nextIndex' (setEntry key v entries) rest
      ArrayItem _ Nothing value False False -> do
        v <- constScalar ctx value
        let (index, nextIndex') = takeAutoKey nextIndex
        go nextIndex' (setEntry (ArrayKeyInt index) v entries) rest
    -- the next automatic key is the largest integer key plus one, even when
    -- that key is negative; with no integer key yet it starts at zero
    takeAutoKey next = case next of
      Nothing -> (0, Just 1)
      Just i -> (i, Just (i + 1))
    setEntry key value entries
      | any ((== key) . fst) entries =
          map (\(k, v) -> if k == key then (k, value) else (k, v)) entries
      | otherwise = entries ++ [(key, value)]

arrayKeyFromScalar :: ConstScalar -> Maybe ArrayKey
arrayKeyFromScalar = \case
  CSInt n -> Just (ArrayKeyInt n)
  CSString bytes -> Just (arrayKeyFromString bytes)
  CSBool b -> Just (ArrayKeyInt (if b then 1 else 0))
  CSNull -> Just (ArrayKeyString BS.empty)
  CSFloat d
    | isNaN d || isInfinite d -> Nothing
    | truncated < phpIntMin || truncated > phpIntMax -> Nothing
    | otherwise -> Just (ArrayKeyInt truncated)
    where
      truncated = truncate d
  _ -> Nothing

arrayKeyFromString :: BS.ByteString -> ArrayKey
arrayKeyFromString bytes =
  case reads (BSC.unpack bytes) :: [(Integer, String)] of
    [(n, "")]
      | n >= phpIntMin && n <= phpIntMax && BSC.pack (show n) == bytes -> ArrayKeyInt n
    _ -> ArrayKeyString bytes

-- | PHP promotes signed 64-bit integer overflow to a float.
phpIntMin, phpIntMax :: Integer
phpIntMin = -9223372036854775808
phpIntMax = 9223372036854775807

intScalar :: Integer -> ConstScalar
intScalar value
  | value >= phpIntMin && value <= phpIntMax = CSInt value
  | otherwise = CSFloat (fromInteger value)

unaryScalar :: UnOp -> ConstScalar -> Maybe ConstScalar
unaryScalar op v = case op of
  OpUnaryMinus -> do
    v' <- numericScalar v
    case v' of
      CSInt n -> Just (intScalar (negate n))
      CSFloat d -> Just (CSFloat (negate d))
      _ -> Nothing
  OpUnaryPlus -> numericScalar v
  OpBoolNot -> Just (CSBool (not (scalarTruthy v)))
  OpBitNot -> case v of
    CSString bytes -> Just (CSString (BS.pack [fromIntegral (complement byte) | byte <- BS.unpack bytes]))
    _ -> do
      n <- bitOperand v
      Just (CSInt (wrapInt64 (complement n)))
  _ -> Nothing

-- | Fold compile-time casts (PHP 8.5 allows casts in constant expressions).
castScalar :: CastType -> ConstScalar -> Maybe ConstScalar
castScalar cast value = case cast of
  CastBool -> Just (CSBool (scalarTruthy value))
  CastInt -> case value of
    CSInt n -> Just (CSInt n)
    CSFloat d -> CSInt <$> doubleToInt d
    CSBool b -> Just (CSInt (if b then 1 else 0))
    CSNull -> Just (CSInt 0)
    CSString bytes -> CSInt <$> castStringToInt bytes
    CSArray entries -> Just (CSInt (if null entries then 0 else 1))
    CSUnknownPath _ -> Nothing
  CastFloat -> case value of
    CSInt n -> Just (CSFloat (fromInteger n))
    CSFloat d -> Just (CSFloat d)
    CSBool b -> Just (CSFloat (if b then 1 else 0))
    CSNull -> Just (CSFloat 0)
    CSString bytes -> CSFloat <$> castStringToFloat bytes
    CSArray entries -> Just (CSFloat (if null entries then 0 else 1))
    CSUnknownPath _ -> Nothing
  CastString -> CSString <$> scalarToString value
  CastArray -> case value of
    CSArray entries -> Just (CSArray entries)
    CSNull -> Just (CSArray [])
    CSUnknownPath _ -> Nothing
    scalar -> Just (CSArray [(ArrayKeyInt 0, scalar)])
  CastObject -> Nothing

-- | PHP's scalar-to-string conversion for the values whose text is exact.
-- Floats use the runtime precision setting, so they are left unfolded.
scalarToString :: ConstScalar -> Maybe BS.ByteString
scalarToString = \case
  CSString bytes -> Just bytes
  CSInt n -> Just (BSC.pack (show n))
  CSBool b -> Just (if b then BSC.pack "1" else BS.empty)
  CSNull -> Just BS.empty
  _ -> Nothing

doubleToInt :: Double -> Maybe Integer
doubleToInt d
  | isNaN d || isInfinite d = Nothing
  | truncated < phpIntMin || truncated > phpIntMax = Nothing
  | otherwise = Just truncated
  where
    truncated = truncate d

-- | PHP string casts read the leading numeric prefix and yield zero when the
-- string does not start with a number: @(int)"1abc"@ is 1, @(int)"abc"@ is 0.
castStringToInt :: BS.ByteString -> Maybe Integer
castStringToInt bytes = case numericPrefixValue bytes of
  Nothing -> Just 0
  Just (NumericInt n) -> Just n
  Just (NumericFloat d) -> Just (doubleToIntSaturating d)
  Just (NumericOverflowFloat d) -> Just (doubleToIntSaturating d)

-- | PHP's string-to-integer cast saturates a finite out-of-range value to the
-- 64-bit integer bounds.
doubleToIntSaturating :: Double -> Integer
doubleToIntSaturating d
  | isNaN d = 0
  | d >= fromInteger phpIntMax = phpIntMax
  | d <= fromInteger phpIntMin = phpIntMin
  | otherwise = truncate d

castStringToFloat :: BS.ByteString -> Maybe Double
castStringToFloat bytes = Just $ case numericPrefixValue bytes of
  Nothing -> 0
  Just value -> fromMaybe 0 (numericValueDouble value)

-- | PHP's numeric-string coercion for arithmetic operands.
numericScalar :: ConstScalar -> Maybe ConstScalar
numericScalar = \case
  CSInt n -> Just (CSInt n)
  CSFloat d -> Just (CSFloat d)
  CSBool b -> Just (CSInt (if b then 1 else 0))
  CSNull -> Just (CSInt 0)
  CSString bytes -> case numericStringValue bytes of
    Just (NumericInt n) -> Just (CSInt n)
    Just (NumericFloat d) -> Just (CSFloat d)
    Just (NumericOverflowFloat d) -> Just (CSFloat d)
    Nothing -> Nothing
  _ -> Nothing

wrapInt64 :: Integer -> Integer
wrapInt64 n =
  let modulus = 2 ^ (64 :: Int)
      m = n `mod` modulus
  in if m >= 2 ^ (63 :: Int) then m - modulus else m

powScalar :: ConstScalar -> ConstScalar -> Maybe ConstScalar
powScalar l r = do
  l' <- numericScalar l
  r' <- numericScalar r
  case (l', r') of
    (CSInt a, CSInt b)
      | b >= 0 ->
          -- PHP computes an integer power exactly and converts an overflowing
          -- result to float once, so keep the exact integer result.
          case powInteger a b of
            Just value
              | value >= phpIntMin && value <= phpIntMax -> Just (CSInt value)
              | otherwise -> Just (CSFloat (doublePowInteger a b))
            Nothing -> Just (CSFloat (doublePowInteger a b))
      | a /= 0 -> Just (CSFloat (fromInteger a ** fromInteger b))
      | otherwise -> Nothing
    (CSInt a, CSFloat b) -> Just (CSFloat (fromInteger a ** b))
    (CSFloat a, CSInt b) -> Just (CSFloat (a ** fromInteger b))
    (CSFloat a, CSFloat b) -> Just (CSFloat (a ** b))
    _ -> Nothing
  where
    -- | Exact power for any exponent whose result fits in a manageable
    -- integer; beyond 1100 a base of magnitude two or more is already
    -- infinite as a double.
    powInteger base power
      | power == 0 = Just 1
      | base == 0 = Just 0
      | base == 1 = Just 1
      | base == -1 = Just (if even power then 1 else -1)
      | power > 1100 = Nothing
      | otherwise = Just (base ^ power)
    -- | PHP's integer power overflow evaluates by repeated squaring in
    -- floating point, which rounds differently from libm @pow@.
    doublePowInteger base power = go 1 (fromInteger base) power
      where
        go acc _ 0 = acc
        go acc factor e
          | odd e = go (acc * factor) (factor * factor) (e `div` 2)
          | otherwise = go acc (factor * factor) (e `div` 2)

bitOperand :: ConstScalar -> Maybe Integer
bitOperand = \case
  CSInt n -> Just n
  CSBool b -> Just (if b then 1 else 0)
  CSFloat d -> Just (doubleToIntSaturating d)
  CSNull -> Just 0
  CSString bytes -> castStringToInt bytes
  _ -> Nothing

bitwiseScalar
  :: Bool
  -> (Integer -> Integer -> Integer)
  -> ConstScalar -> ConstScalar -> Maybe ConstScalar
bitwiseScalar shorter op l r = case (l, r) of
  (CSString a, CSString b) -> Just (CSString (stringBitwise shorter op a b))
  _ -> do
    a <- bitOperand l
    b <- bitOperand r
    Just (CSInt (wrapInt64 (op a b)))

-- | PHP bytewise string bitwise operation: @&@ keeps the shorter length; @|@
-- and @^@ keep the longer length with the shorter operand padded by NUL bytes.
stringBitwise
  :: Bool -> (Integer -> Integer -> Integer)
  -> BS.ByteString -> BS.ByteString -> BS.ByteString
stringBitwise shorter op a b =
  BS.pack
    [ fromIntegral (fromInteger (op (byteAt a i) (byteAt b i)) .&. (0xff :: Integer))
    | i <- [0 .. resultLen - 1]
    ]
  where
    lenA = BS.length a
    lenB = BS.length b
    resultLen = if shorter then min lenA lenB else max lenA lenB
    byteAt bytes i
      | i < BS.length bytes = toInteger (BS.index bytes i)
      | otherwise = 0

shiftLeftScalar :: ConstScalar -> ConstScalar -> Maybe ConstScalar
shiftLeftScalar l r = case (bitOperand l, bitOperand r) of
  (Just a, Just b)
    | b < 0 -> Nothing
    | b >= 64 -> Just (CSInt 0)
    | otherwise -> Just (CSInt (wrapInt64 (a * (2 ^ b))))
  _ -> Nothing

shiftRightScalar :: ConstScalar -> ConstScalar -> Maybe ConstScalar
shiftRightScalar l r = case (bitOperand l, bitOperand r) of
  (Just a, Just b)
    | b < 0 -> Nothing
    | b >= 64 -> Just (CSInt (if a < 0 then -1 else 0))
    | otherwise -> Just (CSInt (a `div` (2 ^ b)))
  _ -> Nothing

arithScalar
  :: (Integer -> Integer -> Integer)
  -> (Double -> Double -> Double)
  -> ConstScalar -> ConstScalar -> Maybe ConstScalar
arithScalar intOp floatOp l r = do
  l' <- numericScalar l
  r' <- numericScalar r
  case (l', r') of
    (CSInt a, CSInt b) ->
      let result = intOp a b
      in if result >= phpIntMin && result <= phpIntMax
           then Just (CSInt result)
           else Just (CSFloat (floatOp (fromInteger a) (fromInteger b)))
    (CSInt a, CSFloat b) -> Just (CSFloat (floatOp (fromInteger a) b))
    (CSFloat a, CSInt b) -> Just (CSFloat (floatOp a (fromInteger b)))
    (CSFloat a, CSFloat b) -> Just (CSFloat (floatOp a b))
    _ -> Nothing

isNaNValue :: ConstScalar -> Bool
isNaNValue (CSFloat d) = isNaN d
isNaNValue _ = False

compareScalar :: ConstScalar -> ConstScalar -> Maybe Ordering
compareScalar (CSInt a) (CSInt b) = Just (compare a b)
compareScalar (CSFloat a) (CSFloat b)
  | isNaN a || isNaN b = Nothing
  | otherwise = Just (compare a b)
compareScalar (CSInt a) (CSFloat b)
  | isNaN b = Nothing
  | otherwise = Just (compare (fromInteger a) b)
compareScalar (CSFloat a) (CSInt b)
  | isNaN a = Nothing
  | otherwise = Just (compare a (fromInteger b))
compareScalar (CSString a) (CSString b) = compareNumericStrings a b
compareScalar (CSInt a) (CSString b) = numberStringOrdering (CSInt a) b
compareScalar (CSString a) (CSInt b) = invertOrdering <$> numberStringOrdering (CSInt b) a
compareScalar (CSFloat a) (CSString b) = numberStringOrdering (CSFloat a) b
compareScalar (CSString a) (CSFloat b) = invertOrdering <$> numberStringOrdering (CSFloat b) a
compareScalar (CSArray a) (CSArray b) = compareConstArrays a b
compareScalar _ _ = Nothing

-- | PHP 8 number-to-string comparison: numeric strings compare numerically,
-- non-numeric strings compare after converting the number to a string.
numberStringOrdering :: ConstScalar -> BS.ByteString -> Maybe Ordering
numberStringOrdering number bytes = case numericStringValue bytes of
  Just value -> case number of
    CSInt n -> compareNumericValues (NumericInt n) value
    CSFloat d -> numericValueDouble value >>= compareFiniteFloats d
    _ -> Nothing
  Nothing -> do
    text <- scalarToString number
    Just (compare text bytes)

-- | PHP 8 loose equality of a number and a string: a non-numeric string is
-- never loosely equal to a number.
numberStringEqual :: ConstScalar -> BS.ByteString -> Maybe Bool
numberStringEqual number bytes = case numericStringValue bytes of
  Nothing -> Just False
  Just _ -> fmap (== EQ) (numberStringOrdering number bytes)

invertOrdering :: Ordering -> Ordering
invertOrdering LT = GT
invertOrdering EQ = EQ
invertOrdering GT = LT

-- | PHP's array ordering: shorter arrays are smaller; with equal counts the
-- entries of the left array are compared in key order against the right one.
compareConstArrays
  :: [(ArrayKey, ConstScalar)] -> [(ArrayKey, ConstScalar)] -> Maybe Ordering
compareConstArrays a b
  | length a /= length b = Just (compare (length a) (length b))
  | otherwise = go a
  where
    go [] = Just EQ
    go ((key, value) : rest) = case lookup key b of
      Nothing -> Nothing
      Just otherValue -> do
        ordering <- compareConstArrayValue value otherValue
        case ordering of
          EQ -> go rest
          _ -> Just ordering

compareConstArrayValue :: ConstScalar -> ConstScalar -> Maybe Ordering
compareConstArrayValue l r
  | CSString lString <- l, CSNull <- r = Just (compare lString BS.empty)
  | CSNull <- l, CSString rString <- r = Just (compare BS.empty rString)
  | isBoolOrNull l || isBoolOrNull r = Just (compare (scalarTruthy l) (scalarTruthy r))
  | isNaNValue l || isNaNValue r = Nothing
  | otherwise = compareScalar l r
  where
    isBoolOrNull = \case
      CSBool _ -> True
      CSNull -> True
      _ -> False

-- | Compare two PHP strings using numeric comparison when both parse as
-- numbers, but fall back to byte comparison when unequal numeric strings
-- overflow to the same infinity, as PHP does.
compareNumericStrings :: BS.ByteString -> BS.ByteString -> Maybe Ordering
compareNumericStrings a b =
  case (numericStringValue a, numericStringValue b) of
    (Just x, Just y)
      | a /= b, x == y,
        numericStringNeedsByteFallback x,
        numericStringNeedsByteFallback y ->
          Just (compare a b)
      | otherwise -> compareNumericValues x y
    _ -> Just (compare a b)

-- | Numeric strings whose float conversion lost range information (integer-form
-- digits beyond int64, or an overflowing decimal exponent) fall back to byte
-- comparison when they compare equal as floats, matching PHP.
numericStringNeedsByteFallback :: NumericValue -> Bool
numericStringNeedsByteFallback = \case
  NumericFloat value -> isInfinite value
  NumericOverflowFloat _ -> True
  _ -> False

relationalScalar
  :: (Ordering -> Bool) -> ConstScalar -> ConstScalar -> Maybe ConstScalar
relationalScalar check l r
  | CSArray _ <- l, CSArray _ <- r = CSBool . check <$> compareScalar l r
  | CSArray _ <- l = Nothing
  | CSArray _ <- r = Nothing
  | CSString lString <- l, CSNull <- r =
      Just (CSBool (check (compare lString BS.empty)))
  | CSNull <- l, CSString rString <- r =
      Just (CSBool (check (compare BS.empty rString)))
  | CSUnknownPath _ <- l, CSNull <- r =
      Just (CSBool (check GT))
  | CSNull <- l, CSUnknownPath _ <- r =
      Just (CSBool (check LT))
  | isBoolOrNull l || isBoolOrNull r =
      Just (CSBool (check (compare (scalarTruthy l) (scalarTruthy r))))
  | isNaNValue l || isNaNValue r = Just (CSBool False)
  | otherwise = CSBool . check <$> compareScalar l r
  where
    isBoolOrNull = \case
      CSBool _ -> True
      CSNull -> True
      _ -> False

-- | PHP's spaceship follows the same coercive comparison rules as `<` and `>`.
spaceshipScalar :: ConstScalar -> ConstScalar -> Maybe ConstScalar
spaceshipScalar l r = fmap orderingToInt coercedOrdering
  where
    coercedOrdering
      | CSArray _ <- l, CSArray _ <- r = compareScalar l r
      | CSArray _ <- l = Nothing
      | CSArray _ <- r = Nothing
      | CSString lString <- l, CSNull <- r = Just (compare lString BS.empty)
      | CSNull <- l, CSString rString <- r = Just (compare BS.empty rString)
      | CSUnknownPath _ <- l, CSNull <- r = Just GT
      | CSNull <- l, CSUnknownPath _ <- r = Just LT
      | isBoolOrNull l || isBoolOrNull r = Just (compare (scalarTruthy l) (scalarTruthy r))
      | isNaNValue l || isNaNValue r = Nothing
      | otherwise = compareScalar l r
    isBoolOrNull = \case
      CSBool _ -> True
      CSNull -> True
      _ -> False
    orderingToInt o = CSInt (case o of { LT -> -1; EQ -> 0; GT -> 1 })

unknownAbsolutePathEqualsString :: BS.ByteString -> Maybe Bool
unknownAbsolutePathEqualsString bytes
  | isAbsolutePath (BSC.unpack bytes) = Nothing
  | otherwise = Just False

data NumericValue
  = NumericInt !Integer
  | NumericFloat !Double
  | NumericOverflowFloat !Double
  deriving (Eq, Show)

numericStringValue :: BS.ByteString -> Maybe NumericValue
numericStringValue bytes =
  case parseNumericPrefix (stripPhpWhitespace (BSC.unpack bytes)) of
    Just (value, "") -> Just value
    _ -> Nothing

-- | The leading numeric prefix of a string, ignoring trailing characters, for
-- PHP's @(int)@ and @(float)@ casts.
numericPrefixValue :: BS.ByteString -> Maybe NumericValue
numericPrefixValue bytes =
  fst <$> parseNumericPrefix (dropWhile isPhpWhitespace (BSC.unpack bytes))

stripPhpWhitespace :: String -> String
stripPhpWhitespace = reverse . dropWhile isPhpWhitespace . reverse . dropWhile isPhpWhitespace

isPhpWhitespace :: Char -> Bool
isPhpWhitespace c = c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v' || c == '\f'

parseNumericPrefix :: String -> Maybe (NumericValue, String)
parseNumericPrefix input = do
  let (sign, afterSign) = case input of
        ('-':rest) -> ((-1) :: Integer, rest)
        ('+':rest) -> (1, rest)
        _ -> (1, input)
      (integerDigits, afterInteger) = span isAsciiDigit afterSign
      (hasFraction, fractionDigits, afterFraction) = case afterInteger of
        ('.':rest) -> let (digits, remaining) = span isAsciiDigit rest in (True, digits, remaining)
        _ -> (False, "", afterInteger)
  if null integerDigits && null fractionDigits
    then Nothing
    else do
      let (hasExponent, exponentValue, remaining) = parseExponent afterFraction
      if not hasFraction && not hasExponent
        then
          let signed = sign * digitsToInteger integerDigits
              value
                | signed >= phpIntMin && signed <= phpIntMax = NumericInt signed
                | otherwise = NumericOverflowFloat (fromInteger signed)
          in Just (value, remaining)
        else
          let mantissaDigits = integerDigits ++ fractionDigits
              significant = dropWhile (== '0') mantissaDigits
          in if null significant
               then Just (NumericFloat 0, remaining)
               else
                 let leadingZeros = length mantissaDigits - length significant
                     magnitude = exponentValue + toInteger (length integerDigits - leadingZeros) - 1
                 in if magnitude > 309
                      then Just (NumericFloat (if sign < 0 then -1 / 0 else 1 / 0), remaining)
                      else if magnitude < -325
                        then Just (NumericFloat 0, remaining)
                        else if length mantissaDigits > 2000
                          then
                            let integerValue = digitsToDouble integerDigits
                                fractionValue = digitsToDouble fractionDigits / (10 ** fromIntegral (length fractionDigits))
                                scale = 10 ** fromIntegral (exponentValue :: Integer) :: Double
                            in Just (NumericFloat (fromIntegral sign * (integerValue + fractionValue) * scale), remaining)
                          else
                            let normalized =
                                  (if sign < 0 then "-" else "")
                                    <> (if null integerDigits then "0" else integerDigits)
                                    <> (if null fractionDigits then "" else "." <> fractionDigits)
                                    <> (if hasExponent then "e" ++ show (exponentValue :: Integer) else "")
                            in case readMaybe normalized :: Maybe Double of
                                 Just numericFloat -> Just (NumericFloat numericFloat, remaining)
                                 Nothing -> Nothing
  where
    isAsciiDigit c = c >= '0' && c <= '9'
    digitsToDouble :: String -> Double
    digitsToDouble = foldl (\acc digit -> acc * 10 + fromIntegral (fromEnum digit - fromEnum '0')) 0
    digitsToInteger :: String -> Integer
    digitsToInteger = foldl (\acc digit -> acc * 10 + toInteger (fromEnum digit - fromEnum '0')) 0
    parseExponent remaining = case remaining of
      (marker:rest) | marker == 'e' || marker == 'E' ->
        let (exponentSign, digitsInput) = case rest of
              ('-':more) -> ((-1) :: Integer, more)
              ('+':more) -> (1, more)
              _ -> (1, rest)
            (digits, afterDigits) = span isAsciiDigit digitsInput
        in if null digits
             then (False, 0, remaining)
             else (True, fromIntegral (exponentSign * digitsToInteger digits), afterDigits)
      _ -> (False, 0, remaining)

compareNumericValues :: NumericValue -> NumericValue -> Maybe Ordering
compareNumericValues (NumericInt a) (NumericInt b) = Just (compare a b)
compareNumericValues (NumericInt _) (NumericOverflowFloat d)
  -- An integer-form string beyond int64 is outside [phpIntMin, phpIntMax], so
  -- its sign decides the ordering against any in-range integer.
  | d > 0 = Just LT
  | d < 0 = Just GT
  | otherwise = Nothing
compareNumericValues (NumericOverflowFloat d) (NumericInt b) =
  invertOrdering <$> compareNumericValues (NumericInt b) (NumericOverflowFloat d)
compareNumericValues a b = do
  x <- numericValueDouble a
  y <- numericValueDouble b
  compareFiniteFloats x y

numericValueDouble :: NumericValue -> Maybe Double
numericValueDouble = \case
  NumericInt n -> Just (fromInteger n)
  NumericFloat d -> Just d
  NumericOverflowFloat d -> Just d

compareFiniteFloats :: Double -> Double -> Maybe Ordering
compareFiniteFloats x y
  | isNaN x || isNaN y = Nothing
  | otherwise = Just (compare x y)

-- | Equality for scalar constants, only where PHP's comparison is unambiguous.
eqScalar :: ConstScalar -> ConstScalar -> Maybe Bool
eqScalar (CSArray a) (CSArray b) = eqConstArrays a b
eqScalar (CSArray a) (CSBool b) = Just (not (null a) == b)
eqScalar (CSBool a) (CSArray b) = Just (a == not (null b))
eqScalar (CSArray a) CSNull = Just (null a)
eqScalar CSNull (CSArray a) = Just (null a)
eqScalar (CSArray _) _ = Nothing
eqScalar _ (CSArray _) = Nothing
eqScalar l r = case (l, r) of
  (CSInt a, CSInt b) -> Just (a == b)
  (CSFloat a, CSFloat b) -> Just (a == b)
  (CSInt a, CSFloat b) -> Just (fromInteger a == b)
  (CSFloat a, CSInt b) -> Just (a == fromInteger b)
  (CSNull, CSNull) -> Just True
  (CSNull, CSInt b) -> Just (b == 0)
  (CSInt a, CSNull) -> Just (a == 0)
  (CSNull, CSFloat b) -> Just (b == 0)
  (CSFloat a, CSNull) -> Just (a == 0)
  (CSNull, CSString b) -> Just (BS.null b)
  (CSString a, CSNull) -> Just (BS.null a)
  (CSBool a, b) -> Just (a == scalarTruthy b)
  (a, CSBool b) -> Just (scalarTruthy a == b)
  (CSString a, CSString b)
    | a == b -> Just True
    | otherwise -> fmap (== EQ) (compareNumericStrings a b)
  (CSInt _, CSString b) -> numberStringEqual l b
  (CSString a, CSInt _) -> numberStringEqual r a
  (CSFloat _, CSString b) -> numberStringEqual l b
  (CSString a, CSFloat _) -> numberStringEqual r a
  (CSUnknownPath _, CSString b) -> unknownAbsolutePathEqualsString b
  (CSString b, CSUnknownPath _) -> unknownAbsolutePathEqualsString b
  (CSUnknownPath _, CSNull) -> Just False
  (CSNull, CSUnknownPath _) -> Just False
  (CSUnknownPath a, CSUnknownPath b) -> Just (a == b)
  _ -> Nothing

identicalScalar :: ConstScalar -> ConstScalar -> Maybe Bool
identicalScalar (CSUnknownPath a) (CSUnknownPath b) = Just (a == b)
identicalScalar (CSUnknownPath _) (CSString b) = unknownAbsolutePathEqualsString b
identicalScalar (CSString b) (CSUnknownPath _) = unknownAbsolutePathEqualsString b
identicalScalar (CSArray a) (CSArray b) = identicalConstArrays a b
identicalScalar (CSArray _) _ = Just False
identicalScalar _ (CSArray _) = Just False
identicalScalar l r = Just (l == r)

-- | PHP's loose array equality: the same key/value pairs in any order.
eqConstArrays
  :: [(ArrayKey, ConstScalar)] -> [(ArrayKey, ConstScalar)] -> Maybe Bool
eqConstArrays a b
  | length a /= length b = Just False
  | otherwise = go a
  where
    go [] = Just True
    go ((key, value) : rest) = case lookup key b of
      Nothing -> Just False
      Just otherValue -> do
        sameValue <- eqScalar value otherValue
        if sameValue then go rest else Just False

-- | PHP's strict array identity: the same key/value pairs in the same order,
-- with values identical by type and value.
identicalConstArrays
  :: [(ArrayKey, ConstScalar)] -> [(ArrayKey, ConstScalar)] -> Maybe Bool
identicalConstArrays a b
  | length a /= length b = Just False
  | otherwise = go a b
  where
    go [] [] = Just True
    go ((keyA, valueA) : restA) ((keyB, valueB) : restB)
      | keyA /= keyB = Just False
      | otherwise = do
          sameValue <- identicalScalar valueA valueB
          if sameValue then go restA restB else Just False
    go _ _ = Just False

-- | PHP's modulo converts both numeric operands to integers, truncating floats.
modOperand :: ConstScalar -> Maybe Integer
modOperand value = do
  coerced <- numericScalar value
  case coerced of
    CSInt n -> Just n
    CSFloat d -> doubleToInt d
    _ -> Nothing

binaryScalar :: BinOp -> ConstScalar -> ConstScalar -> Maybe ConstScalar
binaryScalar op l r = case op of
  OpAdd -> case (l, r) of
    (CSArray a, CSArray b) ->
      Just (CSArray (a ++ filter (\(key, _) -> not (any ((== key) . fst) a)) b))
    _ -> arithScalar (+) (+) l r
  OpSub -> arithScalar (-) (-) l r
  OpMul -> arithScalar (*) (*) l r
  OpDiv -> do
    l' <- numericScalar l
    r' <- numericScalar r
    case (l', r') of
      (CSInt a, CSInt b) | b /= 0 ->
        if a `mod` b == 0
          then Just (intScalar (a `div` b))
          else Just (CSFloat (fromInteger a / fromInteger b))
      (CSInt a, CSFloat b) | b /= 0 -> Just (CSFloat (fromInteger a / b))
      (CSFloat a, CSInt b) | b /= 0 -> Just (CSFloat (a / fromInteger b))
      (CSFloat a, CSFloat b) | b /= 0 -> Just (CSFloat (a / b))
      _ -> Nothing
  OpMod -> do
    a <- modOperand l
    b <- modOperand r
    if b /= 0 then Just (CSInt (a `rem` b)) else Nothing
  OpPow -> powScalar l r
  OpBitAnd -> bitwiseScalar True (.&.) l r
  OpBitOr -> bitwiseScalar False (.|.) l r
  OpBitXor -> bitwiseScalar True xor l r
  OpShiftLeft -> shiftLeftScalar l r
  OpShiftRight -> shiftRightScalar l r
  OpConcat -> do
    a <- scalarToString l
    b <- scalarToString r
    Just (CSString (BS.append a b))
  OpBoolAnd -> Just (CSBool (scalarTruthy l && scalarTruthy r))
  OpBoolOr -> Just (CSBool (scalarTruthy l || scalarTruthy r))
  OpLogicalAnd -> Just (CSBool (scalarTruthy l && scalarTruthy r))
  OpLogicalOr -> Just (CSBool (scalarTruthy l || scalarTruthy r))
  OpLogicalXor -> Just (CSBool (scalarTruthy l /= scalarTruthy r))
  OpIdentical -> CSBool <$> identicalScalar l r
  OpNotIdentical -> CSBool . not <$> identicalScalar l r
  OpEq -> CSBool <$> eqScalar l r
  OpNotEq -> (CSBool . not) <$> eqScalar l r
  OpLt -> relationalScalar (== LT) l r
  OpLte -> relationalScalar (/= GT) l r
  OpGt -> relationalScalar (== GT) l r
  OpGte -> relationalScalar (/= LT) l r
  OpSpaceship -> spaceshipScalar l r
  _ -> Nothing

-- | PHP's truthiness for a compile-time expression, or 'Nothing' when the
-- value is not a compile-time constant.
constTruthy :: MagicContext -> Expr Span -> Maybe Bool
constTruthy ctx expr = case constScalar ctx expr of
  Just value -> Just (scalarTruthy value)
  Nothing -> case expr of
    ExprArray _ items -> arrayTruthy items
    ExprClassConstFetch _ (ClassTargetName _) constName
      | isClassNameConstant constName -> Just True
    _ -> Nothing

-- | PHP's array truthiness: an array is truthy when at least one element
-- survives array unpacking. Unpacking an unknown value leaves the result
-- unknown instead of assuming a syntactic item produces an element.
arrayTruthy :: [ArrayItem a] -> Maybe Bool
arrayTruthy = go False
  where
    go seen [] = Just seen
    go True _ = Just True
    go False (item : rest) = case itemState item of
      Just True -> Just True
      Just False -> go False rest
      Nothing -> case go False rest of
        Just True -> Just True
        _ -> Nothing
    itemState = \case
      ArrayItemEmpty _ -> Just False
      ArrayItem _ _ value True _ -> constArrayTruthy value
      ArrayItem _ _ _ False _ -> Just True
    constArrayTruthy = \case
      ExprArray _ items -> arrayTruthy items
      _ -> Nothing

-- | Whether a surviving expression contains a class-like declaration whose
-- constant initializer still holds a non-static closure. Member checks for
-- declarations parsed while a constant-expression initializer is being read
-- are deferred until the enclosing expression has been pruned.
hasDeferredMemberClosure :: MagicContext -> Expr Span -> Bool
hasDeferredMemberClosure ctx expr =
  any anonClassMemberClosure (allExprs pruned)
    || any stmtListHasClosure (statementLists pruned)
  where
    pruned = pruneFoldedConstantBranches ctx expr
    anonymousClassMagic = ctx
      { magicClass = Just "class@anonymous"
      , magicTrait = Nothing
      , magicFunction = Nothing
      , magicMethod = Nothing
      }
    anonClassMemberClosure = \case
      ExprNewAnonClass _ _ _ _ _ _ members ->
        classMembersHaveClosure anonymousClassMagic members
      _ -> False
    statementLists e =
      [ stmts
      | node <- allExprs e
      , stmts <- statementsOf node
      ]
    statementsOf = \case
      ExprClosure _ _ _ _ _ _ _ stmts -> [stmts]
      ExprNewAnonClass _ _ _ _ _ _ members -> concatMap memberStatements members
      _ -> []
    memberStatements = \case
      MemberMethod md -> maybe [] (: []) (methodBody md)
      MemberProperty pd -> [ss | hook <- propHooks pd, HookBlock ss <- [hookBody hook]]
      MemberConst _ -> []
      MemberTraitUse _ -> []
      MemberEnumCase _ -> []
    stmtListHasClosure stmts =
      any (\stmt -> getAny (foldStmt (\s -> Any (stmtHasClosure s)) stmt)) stmts
    stmtHasClosure = \case
      StmtClass _ cd ->
        classMembersHaveClosure (declarationMagic (Just (qualifiedNameText (identName (className cd)))) Nothing) (classMembers cd)
      StmtInterface _ id' ->
        classMembersHaveClosure (declarationMagic (Just (qualifiedNameText (identName (ifaceName id')))) Nothing) (ifaceMembers id')
      StmtTrait _ td ->
        classMembersHaveClosure (declarationMagic Nothing (Just (qualifiedNameText (identName (traitName td))))) (traitMembers td)
      StmtEnum _ ed ->
        classMembersHaveClosure (declarationMagic (Just (qualifiedNameText (identName (enumName ed)))) Nothing) (enumMembers ed)
      _ -> False
    declarationMagic classText traitText = ctx
      { magicClass = classText
      , magicTrait = traitText
      , magicFunction = Nothing
      , magicMethod = Nothing
      }
    identName (Ident _ name) = name
    qualifiedNameText = qualifyMagicName (magicNamespace ctx)
    classMembersHaveClosure membersCtx = any (memberHasClosure membersCtx)
    memberHasClosure membersCtx = \case
      MemberConst cd -> any (containsNonStaticClosure membersCtx . snd) (constItems cd)
      MemberProperty pd -> any (maybe False (containsNonStaticClosure membersCtx) . snd) (propItems pd)
      MemberMethod _ -> False
      MemberTraitUse _ -> False
      MemberEnumCase _ -> False

-- | Whether any supported closure-naming convention leaves a problem.
-- Accepting the union of PHP 8.2-8.5 means a closure is rejected only when
-- every version rejects it.
hasDeferredClosureProblem :: MagicContext -> Expr Span -> Bool
hasDeferredClosureProblem ctx expr =
  all (\name -> hasDeferredClosureProblemWith (ctx { magicClosureName = name }) expr) closureNamingCandidates

hasDeferredClosureProblemWith :: MagicContext -> Expr Span -> Bool
hasDeferredClosureProblemWith ctx expr
  | not (hasClosureSyntax expr) = False
  | otherwise =
      any nestedDefaultHasClosure (paramsWithContextExpr ctx pruned)
        || hasDeferredMemberClosure ctx pruned
  where
    pruned = pruneFoldedConstantBranches ctx expr
    nestedDefaultHasClosure (param, declaringCtx) =
      maybe False (containsNonStaticClosure declaringCtx) (paramDefault param)

-- | Diagnose a non-static closure in a parameter default. Folded constant
-- branches are pruned first; nested defaults and deferred member checks are
-- traversed once over the surviving expression.
paramDefaultProblem :: MagicContext -> Expr Span -> Maybe String
paramDefaultProblem ctx expr
  | not (hasClosureSyntax expr) = Nothing
  | any (not . (\name -> paramDefaultProblemWith (ctx { magicClosureName = name }) expr)) closureNamingCandidates = Nothing
  | otherwise = Just message
  where
    message = "Closures in constant expressions must be static"

paramDefaultProblemWith :: MagicContext -> Expr Span -> Bool
paramDefaultProblemWith ctx expr
  | not (hasClosureSyntax expr) = False
  | otherwise = containsNonStaticClosure ctx pruned || hasDeferredClosureProblemWith ctx pruned
  where
    pruned = pruneFoldedConstantBranches ctx expr

-- | A class constant or property initializer (used by checkMember).
memberInitializerProblem :: MagicContext -> Expr Span -> Bool
memberInitializerProblem ctx expr =
  all (\name ->
    let current = ctx { magicClosureName = name }
    in containsNonStaticClosure current expr || hasDeferredClosureProblemWith current expr)
    closureNamingCandidates

-- | Collect every parameter together with the magic-constant context of the
-- declaration that owns it. Deferred validation must use each parameter's
-- declaring scope, not one closure context for all of them.
paramsWithContextExpr :: MagicContext -> Expr Span -> [(Param Span, MagicContext)]
paramsWithContextExpr ctx expr = case expr of
  ExprClosure _ attrs _ _ params _ _ stmts ->
    let closureCtx = closureMagicContext ctx
    in concatMap (attrGroupParams ctx) attrs
       ++ map (\p -> (p, closureCtx)) params
       ++ concatMap (paramChildParams closureCtx) params
       ++ concatMap (paramsWithContextStmt closureCtx) stmts
  ExprArrowFunction _ attrs _ _ params _ body ->
    let closureCtx = closureMagicContext ctx
    in concatMap (attrGroupParams ctx) attrs
       ++ map (\p -> (p, closureCtx)) params
       ++ concatMap (paramChildParams closureCtx) params
       ++ paramsWithContextExpr closureCtx body
  ExprNewAnonClass _ attrs _ args _ _ members ->
    let anonymousClassMagic = ctx
          { magicClass = Just "class@anonymous"
          , magicTrait = Nothing
          , magicFunction = Nothing
          , magicMethod = Nothing
          }
    in concatMap (attrGroupParams ctx) attrs
       ++ concatMap (argParams ctx) args
       ++ concatMap (memberParamContexts ctx anonymousClassMagic) members
  _ -> exprChildren (paramsWithContextExpr ctx) (paramsWithContextStmt ctx) expr

paramsWithContextStmt :: MagicContext -> Stmt Span -> [(Param Span, MagicContext)]
paramsWithContextStmt ctx stmt = case stmt of
  StmtFunction _ fn ->
    let functionNameText = case funcName fn of Ident _ n -> n
        declaredName = qualifyMagicName (magicNamespace ctx) functionNameText
        functionCtx = ctx
          { magicClass = Nothing
          , magicTrait = Nothing
          , magicFunction = Just declaredName
          , magicMethod = Just declaredName
          }
    in concatMap (attrGroupParams ctx) (funcAttrs fn)
       ++ map (\p -> (p, functionCtx)) (funcParams fn)
       ++ concatMap (paramChildParams functionCtx) (funcParams fn)
       ++ concatMap (paramsWithContextStmt functionCtx) (funcBody fn)
  StmtClass _ cd ->
    let classCtx = classMagic ctx (identName (className cd))
    in concatMap (attrGroupParams ctx) (classAttrs cd)
       ++ concatMap (memberParamContexts ctx classCtx) (classMembers cd)
  StmtInterface _ iface ->
    let classCtx = classMagic ctx (identName (ifaceName iface))
    in concatMap (attrGroupParams ctx) (ifaceAttrs iface)
       ++ concatMap (memberParamContexts ctx classCtx) (ifaceMembers iface)
  StmtTrait _ tr ->
    let traitCtx = ctx
          { magicClass = Nothing
          , magicTrait = Just (qualifyMagicName (magicNamespace ctx) (identName (traitName tr)))
          , magicFunction = Nothing
          , magicMethod = Nothing
          }
    in concatMap (attrGroupParams ctx) (traitAttrs tr)
       ++ concatMap (memberParamContexts ctx traitCtx) (traitMembers tr)
  StmtEnum _ en ->
    let classCtx = classMagic ctx (identName (enumName en))
    in concatMap (attrGroupParams ctx) (enumAttrs en)
       ++ concatMap (memberParamContexts ctx classCtx) (enumMembers en)
  _ -> stmtChildren (paramsWithContextExpr ctx) (paramsWithContextStmt ctx) stmt
  where
    identName (Ident _ name) = name
    classMagic current name = current
      { magicClass = Just (qualifyMagicName (magicNamespace current) name)
      , magicTrait = Nothing
      , magicFunction = Nothing
      , magicMethod = Nothing
      }

memberParamContexts :: MagicContext -> MagicContext -> ClassMember Span -> [(Param Span, MagicContext)]
memberParamContexts outer classCtx = \case
  MemberMethod md ->
    let methodNameText = case methodName md of Ident _ n -> n
        declaredMethod = case magicClass classCtx of
          Just classNameText -> classNameText <> "::" <> methodNameText
          Nothing -> methodNameText
        methodCtx = classCtx
          { magicFunction = Just methodNameText
          , magicMethod = Just declaredMethod
          }
    in concatMap (attrGroupParams outer) (methodAttrs md)
       ++ map (\p -> (p, methodCtx)) (methodParams md)
       ++ concatMap (paramChildParams methodCtx) (methodParams md)
       ++ maybe [] (concatMap (paramsWithContextStmt methodCtx)) (methodBody md)
  MemberProperty pd ->
    concatMap (attrGroupParams classCtx) (propAttrs pd)
    ++ concatMap (\(_, mVal) -> maybe [] (paramsWithContextExpr classCtx) mVal) (propItems pd)
    ++ concatMap (hookParams classCtx) (propHooks pd)
  MemberConst cd ->
    concatMap (attrGroupParams classCtx) (constAttrs cd)
    ++ concatMap (paramsWithContextExpr classCtx . snd) (constItems cd)
  MemberTraitUse _ -> []
  MemberEnumCase ec ->
    concatMap (attrGroupParams classCtx) (enumCaseAttrs ec)
    ++ maybe [] (paramsWithContextExpr classCtx) (enumCaseVal ec)

paramChildParams :: MagicContext -> Param Span -> [(Param Span, MagicContext)]
paramChildParams ctx param =
  concatMap (attrGroupParams ctx) (paramAttrs param)
  ++ maybe [] (paramsWithContextExpr ctx) (paramDefault param)
  ++ concatMap (hookParams ctx) (paramHooks param)

hookParams :: MagicContext -> PropertyHook Span -> [(Param Span, MagicContext)]
hookParams ctx hook =
  concatMap (attrGroupParams ctx) (hookAttrs hook)
  ++ case hookBody hook of
       HookExpr e -> paramsWithContextExpr ctx e
       HookBlock stmts -> concatMap (paramsWithContextStmt ctx) stmts
       HookAbstract -> []

attrGroupParams :: MagicContext -> AttributeGroup Span -> [(Param Span, MagicContext)]
attrGroupParams ctx (AttributeGroup _ attrs) = concatMap (attrParams ctx) attrs

attrParams :: MagicContext -> Attribute Span -> [(Param Span, MagicContext)]
attrParams ctx (Attribute _ _ args) = concatMap (argParams ctx) args

argParams :: MagicContext -> Arg Span -> [(Param Span, MagicContext)]
argParams ctx (Arg _ _ e _) = paramsWithContextExpr ctx e

-- | Whether a constant expression is @null@; 'Nothing' when it is not a
-- compile-time constant.
constIsNull :: MagicContext -> Expr Span -> Maybe Bool
constIsNull ctx expr = case constScalar ctx expr of
  Just CSNull -> Just True
  Just _ -> Just False
  Nothing -> case expr of
    ExprArray _ _ -> Just False
    ExprClassConstFetch _ (ClassTargetName _) constName
      | isClassNameConstant constName -> Just False
    _ -> Nothing

-- | Whether a static class constant fetch names @::class@, which is always a
-- non-empty class-name string at compile time.
isClassNameConstant :: ClassConstName a -> Bool
isClassNameConstant (ConstNameIdent (Ident _ name)) = T.toLower name == "class"
isClassNameConstant _ = False

-- | Top-level constant declaration statement.
-- Unlike class member constants, global constants forbid visibility modifiers,
-- 'final', type annotations, and reserved keywords as names.
constantIdentifier :: Parser (Ident Span)
constantIdentifier = do
  ident@(Ident _ name) <- identifier
  when (T.toLower name `elem` magicNames) $
    fail "Cannot use a magic constant name in a const declaration"
  pure ident
  where
    -- __PROPERTY__ is not reserved on PHP 8.2 or 8.3.
    magicNames = ["__class__", "__trait__", "__method__", "__function__", "__namespace__", "__dir__", "__file__", "__line__"]

parseConstStmt :: Parser (Stmt Span)
parseConstStmt = withSpan $ do
  attrs <- M.try (parseAttributes <* keyword_ "const")
  items <- parseConstItemWith constantIdentifier `M.sepBy1` comma
  _ <- semi
  pure (\sp -> StmtConst sp (ConstDecl sp attrs Nothing False Nothing items))

-- | Function declaration.
parseFunction :: Parser (Stmt Span)
parseFunction = withSpan $ do
  attrs <- M.try (parseAttributes <* keyword_ "function" <* M.notFollowedBy (symbol "("))
  byRef <- (True <$ symbol "&") <|> pure False
  name <- functionIdentifier
  namespace <- getCurrentNamespace
  let Ident _ functionName = name
      declaredName = qualifyMagicName namespace functionName
      functionMagic = MagicContext namespace Nothing Nothing (Just declaredName) (Just declaredName) "{closure}"
  params <- parens (parseParamList (parseParamInContextWithMagic NonConstructorParam functionMagic))
  retType <- parseReturnType
  Flow.checkFunctionReturnType retType
  body <- braces (Flow.withFunctionScope parseMixedBody)
  pure (\sp -> StmtFunction sp (FunctionDecl sp attrs byRef name params retType body))
  where
    -- PHP preserves @readonly@ as a standalone function name for compatibility.
    functionIdentifier = M.label "identifier" $ lexeme $ withSpan $ M.try $ do
      tok <- rawIdentifier
      if isKeyword tok && T.toLower tok /= "readonly"
        then M.empty
        else pure (\sp -> Ident sp tok)

-- | Promoted parameter context for validating parameter modifiers.
data ParamContext
  = ConstructorParam
  | AbstractConstructorParam
  | NonConstructorParam
  deriving (Eq, Show)

-- | Parameter parsing (supports constructor property promotion & asymmetric visibility).
parseParam :: Parser (Param Span)
parseParam = parseParamInContext ConstructorParam

-- | Parameter parser used for closure and arrow-function parameter lists (and
-- the public entry point), so its defaults see closure magic constants.
parseParamInContext :: ParamContext -> Parser (Param Span)
parseParamInContext pCtx = parseParamInContextWithMagic pCtx (closureMagicContext emptyMagicContext)

parseParamInContextWithMagic :: ParamContext -> MagicContext -> Parser (Param Span)
parseParamInContextWithMagic pCtx magicCtx = withSpan $ do
  attrs <- parseAttributes
  (vis, wVis, isRo, isFin) <- parseParamModifiers
  modifiersEnd <- M.getOffset
  -- A modifier or a hook list promotes the parameter. Hooks follow the
  -- default, so promotion by hooks alone is only known there.
  let promotedByModifier = isJust vis || isJust wVis || isRo
  when promotedByModifier checkPromotionContext
  typ <- optional parseType
  byRef <- (True <$ symbol "&") <|> pure False
  isVariadic <- (True <$ symbol "...") <|> pure False
  when promotedByModifier $ checkNotVariadic isVariadic
  when (isRo && isNothing typ) $
    modifierError "Readonly property must have type"
  when (isJust wVis && isNothing typ) $
    modifierError "Property with asymmetric visibility must have type"
  when promotedByModifier $ checkPromotedType typ
  var <- variableName
  when (isThisVarName var) $
    modifierError "Cannot use $this as parameter"
  suppressedDefault <- paramDefaultCheckSuppressed
  mDef <- optional (symbol "=" *> Flow.deferParentCheck (do
    defaultValue <- withSuppressedParamDefaultCheck parseExpr
    when (not suppressedDefault) $
      case paramDefaultProblem magicCtx defaultValue of
        Just problem -> modifierError problem
        Nothing -> pure ()
    pure defaultValue))
  hasHooks <- (True <$ lookAhead (symbol "{")) <|> pure False
  hooks <- if hasHooks
    then do
      unless promotedByModifier $ do
        checkPromotionContext
        checkNotVariadic isVariadic
        checkPromotedType typ
      when isRo $
        modifierError "Hooked properties cannot be readonly"
      hooks <- parseHookList
      when (null hooks) $
        modifierError "Property hook list must not be empty"
      when (any isAbstractHook hooks) $
        modifierError "Non-abstract property hook must have a body"
      let VarName _ propName = var
      validateHookedProperty True propName vis wVis typ (isJust mDef) hooks
      pure hooks
    else pure []
  when (isFin && not (promotedByModifier || hasHooks)) $
    M.registerParseError (M.FancyError modifiersEnd
      (S.singleton (M.ErrorFail "Cannot use the 'final' modifier on a non-promoted parameter")))
  pure (\sp -> Param sp attrs vis wVis isRo isFin typ byRef isVariadic var mDef hooks)
  where
    checkPromotionContext = case pCtx of
      NonConstructorParam ->
        modifierError "Cannot declare promoted property outside a constructor"
      AbstractConstructorParam ->
        modifierError "Cannot declare promoted property in an abstract constructor"
      ConstructorParam ->
        pure ()
    checkNotVariadic isVariadic = when isVariadic $
      modifierError "Cannot declare variadic promoted property"
    checkPromotedType typ = case typ of
      Just t | Just bad <- disallowedPropertyType t ->
        modifierError ("Property cannot have type " <> T.unpack bad)
      _ -> pure ()

data ParamModifierToken
  = ParamWriteVisibility Visibility
  | ParamReadVisibility Visibility
  | ParamReadonly
  | ParamFinal

data ParamModifierHistory = ParamModifierHistory
  (Maybe Visibility) (Maybe Visibility) ModifierPresence ModifierPresence

stepParamModifier
  :: ParamModifierToken -> ParamModifierHistory
  -> (ParamModifierHistory, [ModifierProblem])
stepParamModifier token (ParamModifierHistory vis wVis ro fin) = case token of
  ParamWriteVisibility v ->
    (ParamModifierHistory vis (Just v) ro fin,
     repeatedVisibility wVis)
  ParamReadVisibility v ->
    (ParamModifierHistory (Just v) wVis ro fin,
     repeatedVisibility vis)
  ParamReadonly ->
    (ParamModifierHistory vis wVis ModifierSeen fin,
     repeatedModifier "readonly" ro)
  ParamFinal ->
    (ParamModifierHistory vis wVis ro ModifierSeen,
     repeatedModifier "final" fin)

parseParamModifiers :: Parser (Maybe Visibility, Maybe Visibility, Bool, Bool)
parseParamModifiers = do
  ParamModifierHistory vis wVis ro fin <- collectModifiers token stepParamModifier
    (ParamModifierHistory Nothing Nothing ModifierAbsent ModifierAbsent)
  checkVisibilityOrdering vis wVis
  pure (vis, wVis, modifierSeen ro, modifierSeen fin)
  where
    token =
      (ParamWriteVisibility <$> parseAsymmetricWriteVis)
      <|> (ParamReadVisibility <$> parseVisibility)
      <|> (ParamReadonly <$ keyword_ "readonly")
      <|> (ParamFinal <$ keyword_ "final")

-- | The enclosing declaration kind in which class members are parsed.
-- PHP applies different member rules to enums, classes, traits, and interfaces.
data ClassContext
  = ClassContext !T.Text !Bool !Bool  -- ^ class name, readonly flag, abstract flag
  | AnonClassContext !Bool         -- ^ anonymous class; readonly flag
  | TraitContext !T.Text          -- ^ trait name
  | EnumContext !T.Text !Bool      -- ^ enum name, backed flag
  | InterfaceContext !T.Text       -- ^ interface name
  deriving (Eq, Show)

-- | Class member declaration.
parseClassMember :: Parser (ClassMember Span)
parseClassMember = parseClassMemberInContext (ClassContext "" False False)

parseClassMemberInContext :: ClassContext -> Parser (ClassMember Span)
parseClassMemberInContext ctx = do
  enclosingReadonly <- pure $ case ctx of
    ClassContext _ ro _ -> ro
    AnonClassContext ro -> ro
    _ -> False
  member <-
    (MemberConst <$> M.try parseConstDecl)
    <|> (MemberTraitUse <$> M.try parseTraitUse)
    <|> (MemberEnumCase <$> M.try parseEnumCase)
    <|> parseMethodOrProperty ctx enclosingReadonly
  member <$ checkMember ctx member

-- | Reject members that PHP forbids in the enclosing declaration kind.
-- Hooked properties are legal in interfaces (PHP 8.4); bare ones are not.
-- | Magic-constant context of declarations inside @ctx@ (members, not methods).
magicContextOf :: Maybe T.Text -> ClassContext -> MagicContext
magicContextOf namespace = \case
  ClassContext name _ _ -> MagicContext namespace (Just (qualifyMagicName namespace name)) Nothing Nothing Nothing "{closure}"
  AnonClassContext _ -> MagicContext namespace (Just "class@anonymous") Nothing Nothing Nothing "{closure}"
  TraitContext name -> MagicContext namespace Nothing (Just (qualifyMagicName namespace name)) Nothing Nothing "{closure}"
  EnumContext name _ -> MagicContext namespace (Just (qualifyMagicName namespace name)) Nothing Nothing Nothing "{closure}"
  InterfaceContext name -> MagicContext namespace (Just (qualifyMagicName namespace name)) Nothing Nothing Nothing "{closure}"

checkMember :: ClassContext -> ClassMember Span -> Parser ()
checkMember ctx member = do
  suppressed <- paramDefaultCheckSuppressed
  namespace <- getCurrentNamespace
  let memberMagic = magicContextOf namespace ctx
  case member of
    MemberConst cd
      | any (containsNew . snd) (constItems cd) ->
          forbidden "New expressions are not supported in this context"
      | not suppressed && any (memberInitializerProblem memberMagic . snd) (constItems cd) ->
          forbidden "Closures in constant expressions must be static"
    MemberProperty (PropertyDecl _ _ _ _ items _)
      | not suppressed && any (maybe False (memberInitializerProblem memberMagic) . snd) items ->
          forbidden "Closures in constant expressions must be static"
    _ -> pure ()
  case (ctx, member) of
    (EnumContext enumName isBacked, MemberEnumCase (EnumCase _ _ (Ident _ caseName) mVal)) -> do
      when (not isBacked && isJust mVal) $
        forbidden ("Case " <> caseName <> " of non-backed enum " <> enumName <> " must not have a value")
      when (isBacked && isNothing mVal) $
        forbidden ("Case " <> caseName <> " of backed enum " <> enumName <> " must have a value")
    (EnumContext _ _, MemberProperty _) -> forbidden "Enums may not include properties"
    (EnumContext _ _, MemberMethod md)
      | any isPromotedParam (methodParams md) -> forbidden "Enums may not include properties"
    (EnumContext enumName _, MemberMethod md) -> do
      let Ident _ mName = methodName md
      when (methodAbstract (methodModifier md)) $
        forbidden ("Enum method " <> enumName <> "::" <> mName <> "() must not be abstract")
    (InterfaceContext ifaceName, MemberConst cd) ->
      case constVis cd of
        Just Private ->
          case constItems cd of
            (Ident _ constName, _) : _ ->
              forbidden ("Access type for interface constant " <> ifaceName <> "::" <> constName <> " must be public")
            [] -> pure ()
        Just Protected ->
          case constItems cd of
            (Ident _ constName, _) : _ ->
              forbidden ("Access type for interface constant " <> ifaceName <> "::" <> constName <> " must be public")
            [] -> pure ()
        _ -> pure ()
    (InterfaceContext ifaceName, MemberMethod md) -> do
      let Ident _ mName = methodName md
          modif = methodModifier md
      when (methodAbstract modif) $
        forbidden ("Interface method " <> ifaceName <> "::" <> mName <> "() must not be abstract")
      when (methodVis modif == Just Private || methodVis modif == Just Protected) $
        forbidden ("Access type for interface method " <> ifaceName <> "::" <> mName <> "() must be public")
      when (methodFinal modif) $
        forbidden ("Interface method " <> ifaceName <> "::" <> mName <> "() must not be final")
    (InterfaceContext _, MemberProperty pd)
      | null (propHooks pd) -> forbidden "Interfaces may not include properties"
      | propVis (propModifier pd) == Just Private || propVis (propModifier pd) == Just Protected ->
          forbidden "Property in interface cannot be protected or private"
      | any (\h -> case hookBody h of HookAbstract -> False; _ -> True) (propHooks pd) ->
          forbidden "Abstract property hook cannot have body"
      | any hookFinal (propHooks pd) ->
          forbidden "Property hook cannot be both abstract and final"
    (InterfaceContext _, MemberTraitUse _) -> forbidden "Cannot use traits inside of interfaces"
    (ClassContext className ro isAbstract, MemberMethod md) -> do
      let Ident _ mName = methodName md
          modif = methodModifier md
          target = if T.null className then mName else className <> "::" <> mName
      when (methodAbstract modif && methodVis modif == Just Private) $
        forbidden ("Abstract function " <> target <> "() cannot be declared private")
      when (methodAbstract modif && not isAbstract) $
        forbidden ("Abstract method " <> mName <> "() must be declared in an abstract class")
      when (ro && any (\p -> isPromotedParam p && isNothing (paramType p)) (methodParams md)) $
        forbidden "Readonly classes cannot declare untyped properties"
      when (ro && any (not . null . paramHooks) (methodParams md)) $
        forbidden "Hooked properties cannot be readonly"
    (AnonClassContext ro, MemberMethod md) -> do
      let Ident _ mName = methodName md
      when (methodAbstract (methodModifier md)) $
        forbidden ("Anonymous class method " <> mName <> "() must not be abstract")
      when (ro && any (\p -> isPromotedParam p && isNothing (paramType p)) (methodParams md)) $
        forbidden "Readonly classes cannot declare untyped properties"
      when (ro && any (not . null . paramHooks) (methodParams md)) $
        forbidden "Hooked properties cannot be readonly"
    (ClassContext _ _ isAbstract, MemberProperty pd)
      | propAbstract (propModifier pd) && not isAbstract ->
          forbidden "Abstract property must be declared in an abstract class"
    (AnonClassContext _, MemberProperty pd)
      | propAbstract (propModifier pd) ->
          forbidden "Anonymous class property must not be abstract"
    (ctx', MemberProperty pd)
      | propReadonly (propModifier pd) || isReadonlyCtx ctx' -> do
          when (isReadonlyCtx ctx' && propStatic (propModifier pd)) $
            forbidden "Readonly classes cannot declare static properties"
          when (isNothing (propType pd)) $
            forbidden $ if propReadonly (propModifier pd)
              then "Readonly property must have type"
              else "Readonly classes cannot declare untyped properties"
          when (any (isJust . snd) (propItems pd)) $
            forbidden "Readonly property cannot have default value"
    (_, MemberEnumCase _) -> forbidden "Enum cases can only be used inside enum declarations"
    _ -> pure ()
  where
    forbidden msg = M.fancyFailure (S.singleton (M.ErrorFail (T.unpack msg)))
    isReadonlyCtx (ClassContext _ ro _) = ro
    isReadonlyCtx (AnonClassContext ro) = ro
    isReadonlyCtx _ = False

parseMethodOrProperty :: ClassContext -> Bool -> Parser (ClassMember Span)
parseMethodOrProperty ctx enclosingReadonly = do
  attrs <- parseAttributes
  isMethod <- (True <$ lookAhead (M.try parseMethodLookAhead)) <|> pure False
  if isMethod
    then MemberMethod <$> parseMethod ctx attrs
    else MemberProperty <$> parseProperty isIface enclosingReadonly attrs
  where
    isIface = case ctx of InterfaceContext _ -> True; _ -> False
    parseMethodLookAhead = do
      _ <- parseMethodModifier
      _ <- optional (symbol "&")
      keyword_ "function"

parseMethod :: ClassContext -> [AttributeGroup Span] -> Parser (MethodDecl Span)
parseMethod ctx attrs = withSpan $ do
  modif <- parseMethodModifier
  keyword_ "function"
  byRef <- (True <$ symbol "&") <|> pure False
  name <- semiReservedIdentifier
  let Ident _ nameText = name
      isCtor = T.toLower nameText == "__construct"
      isIface = case ctx of InterfaceContext _ -> True; _ -> False
      isAbs = methodAbstract modif || isIface
      paramCtx
        | not isCtor = NonConstructorParam
        | isAbs      = AbstractConstructorParam
        | otherwise  = ConstructorParam
  namespace <- getCurrentNamespace
  let (methodClass, methodTrait) = case ctx of
        ClassContext cName _ _ -> (Just (qualifyMagicName namespace cName), Nothing)
        AnonClassContext _ -> (Just "class@anonymous", Nothing)
        TraitContext tName -> (Nothing, Just (qualifyMagicName namespace tName))
        EnumContext eName _ -> (Just (qualifyMagicName namespace eName), Nothing)
        InterfaceContext iName -> (Just (qualifyMagicName namespace iName), Nothing)
      methodMethod = case methodClass of
        Just cName -> cName <> "::" <> nameText
        Nothing -> nameText
      methodMagic = MagicContext namespace methodClass methodTrait (Just nameText) (Just methodMethod) "{closure}"
  params <- parens (parseParamList (parseParamInContextWithMagic paramCtx methodMagic))
  retType <- parseReturnType
  body <- if isAbs
    then semi *> pure Nothing
    else Just <$> braces (Flow.withMethodScope parseMixedBody)
  pure (\sp -> MethodDecl sp attrs modif byRef name params retType body)

-- | Property with optional PHP 8.4 hooks and asymmetric visibility.
--
-- Interface properties are implicitly abstract, so their hooks may omit a
-- body without the @abstract@ modifier.
parseProperty :: Bool -> Bool -> [AttributeGroup Span] -> Parser (PropertyDecl Span)
parseProperty implicitlyAbstract enclosingReadonly attrs = withSpan $ do
  modif <- parsePropertyModifier
  mType <- optional parseType
  when (isJust (propWriteVis modif) && isNothing mType) $
    modifierError "Property with asymmetric visibility must have type"
  case mType of
    Just typ | Just bad <- disallowedPropertyType typ ->
      modifierError ("Property cannot have type " <> T.unpack bad)
    _ -> pure ()
  firstVar <- variableName
  mFirstVal <- optional (symbol "=" *> withSuppressedParamDefaultCheck parseExpr)
  hasHooks <- (True <$ lookAhead (symbol "{")) <|> pure False
  if hasHooks
    then if enclosingReadonly || propReadonly modif
      then M.empty
      else do
        when (propStatic modif) $
          M.fancyFailure (S.singleton (M.ErrorFail "Cannot declare hooks for static property"))
        hooks <- parseHookList
        let hasAbstractHook = any isAbstractHook hooks
        when (not (propAbstract modif || implicitlyAbstract) && hasAbstractHook) $
          modifierError "Non-abstract property hook must have a body"
        when (propAbstract modif && not hasAbstractHook) $
          modifierError "Abstract property must specify at least one abstract hook"
        let VarName _ propName = firstVar
        validateHookedProperty False propName (propVis modif) (propWriteVis modif) mType (isJust mFirstVal) hooks
        pure (\sp -> PropertyDecl sp attrs modif mType [(firstVar, mFirstVal)] hooks)
    else do
      when (propAbstract modif) $
        modifierError "Only hooked properties may be declared abstract"
      restItems <- M.many (comma *> parseItem)
      _ <- semi
      pure (\sp -> PropertyDecl sp attrs modif mType ((firstVar, mFirstVal) : restItems) [])
  where
    parseItem = do
      var <- variableName
      mVal <- optional (symbol "=" *> withSuppressedParamDefaultCheck parseExpr)
      pure (var, mVal)

-- | A braced PHP 8.4 hook list, shared by properties and promoted parameters.
-- Each hook kind may appear at most once.
parseHookList :: Parser [PropertyHook Span]
parseHookList = braces (parsePropertyHooks NoHooks)
  where
    parsePropertyHooks seen =
      (M.lookAhead (C.char '}') *> pure [])
      <|> do
        hook <- parsePropertyHook
        let hookT = hookType hook
        next <- case stepHook hookT seen of
          Left duplicate ->
            M.fancyFailure (S.singleton (M.ErrorFail ("Cannot redeclare property hook \"" <> hookName duplicate <> "\"")))
          Right history -> pure history
        (hook :) <$> parsePropertyHooks next

    hookName HookGet = "get"
    hookName HookSet = "set"

isAbstractHook :: PropertyHook a -> Bool
isAbstractHook h = case hookBody h of
  HookAbstract -> True
  _ -> False

validateHookedProperty
  :: Bool
  -> T.Text
  -> Maybe Visibility
  -> Maybe Visibility
  -> Maybe (Type Span)
  -> Bool
  -> [PropertyHook Span]
  -> Parser ()
validateHookedProperty allowVirtualDefault propName mVis mWriteVis mPropType hasDefault hooks
  | null hooks = pure ()
  | otherwise = do
      let isBacked = any (isBackedHook propName) hooks
          hasGet = any ((== HookGet) . hookType) hooks
          hasSet = any ((== HookSet) . hookType) hooks
          hasAsymmetricVis = maybe False (/= fromMaybe Public mVis) mWriteVis
      when (not allowVirtualDefault && hasDefault && not isBacked) $
        modifierError "Cannot specify default value for virtual hooked property"
      when (not isBacked && hasAsymmetricVis) $ do
        when (hasGet && not hasSet) $
          modifierError "Read-only virtual property must not specify asymmetric visibility"
        when (hasSet && not hasGet) $
          modifierError "Write-only virtual property must not specify asymmetric visibility"
      mapM_ checkSetHookParam hooks
  where
    checkSetHookParam h
      | hookType h == HookSet
      , Just (_, mParamType) <- hookParam h
      , not (isSetParamTypeCompatible mPropType mParamType) =
          modifierError "Type of parameter of set hook must be compatible with property type"
      | otherwise = pure ()

-- | An arrow @set => ...@ hook always writes to the backing store, and any
-- concrete hook body referencing @$this->propName@ in the same scope backs it.
isBackedHook :: T.Text -> PropertyHook a -> Bool
isBackedHook propName hook = case (hookType hook, hookBody hook) of
  (HookSet, HookExpr _) -> True
  (_, HookExpr e)       -> exprReferencesThisProp propName e
  (_, HookBlock stmts)  -> any (stmtReferencesThisProp propName) stmts
  (_, HookAbstract)     -> False

exprReferencesThisProp :: T.Text -> Expr a -> Bool
exprReferencesThisProp propName = maybe False getAny . queryExpr (matchThisProp propName)

matchThisProp :: T.Text -> Expr a -> Maybe Any
matchThisProp propName = \case
  ExprPropertyFetch _ recv member
    | isThisVar recv && memberMatchesProp propName member -> Just (Any True)
  ExprNullsafePropertyFetch _ recv member
    | isThisVar recv && memberMatchesProp propName member -> Just (Any True)
  ExprClosure {}       -> Just (Any False)
  ExprArrowFunction {} -> Just (Any False)
  ExprNewAnonClass _ _ _ args _ _ _ ->
    Just (Any (any (exprReferencesThisProp propName . argExpr) args))
  _                    -> Nothing
  where
    memberMatchesProp name (MemberIdent (Ident _ n)) = n == name
    -- PHP can fold more member names than we can prove here. An unknown
    -- name cannot establish that the property is virtual.
    memberMatchesProp name (MemberExpr e) = maybe True (== name) (constStringExpr e)

    constStringExpr (ExprLit _ (LitString _ s _)) = Just s
    constStringExpr (ExprLit _ (LitInterpolated _ parts)) =
      fmap T.concat (traverse literalPart parts)
    constStringExpr (ExprLit _ (LitHeredoc _ _ s _ _)) = Just s
    constStringExpr (ExprBinary _ OpConcat l r) =
      (<>) <$> constStringExpr l <*> constStringExpr r
    constStringExpr _ = Nothing

    literalPart (StrLit s) = Just s
    literalPart (StrExpr _) = Nothing

stmtReferencesThisProp :: T.Text -> Stmt a -> Bool
stmtReferencesThisProp propName = go
  where
    goExpr = exprReferencesThisProp propName
    go = \case
      StmtFunction {}  -> False
      StmtClass {}     -> False
      StmtInterface {} -> False
      StmtTrait {}     -> False
      StmtEnum {}      -> False
      StmtBlock _ ss   -> any go ss
      StmtIf _ c ts es mElse ->
        goExpr c || any go ts
        || any (\(ec, ess) -> goExpr ec || any go ess) es
        || maybe False (any go) mElse
      StmtWhile _ c ss -> goExpr c || any go ss
      StmtDoWhile _ ss c -> any go ss || goExpr c
      StmtFor _ is cs ns ss ->
        any goExpr is || any goExpr cs || any goExpr ns || any go ss
      StmtForeach _ arr mK v _ ss ->
        goExpr arr || maybe False goExpr mK || goExpr v || any go ss
      StmtSwitch _ c cases ->
        goExpr c || any goCase cases
      StmtTry _ ts catches mFin ->
        any go ts
        || any (any go . catchBody) catches
        || maybe False (any go) mFin
      StmtNamespace _ _ mSs -> maybe False (any go) mSs
      StmtDeclare _ dirs mSs ->
        any (goExpr . declareDirectiveValue) dirs || maybe False (any go) mSs
      leaf -> maybe False getAny (queryStmt (matchThisProp propName) leaf)

    goCase (SwitchCase _ ce ss) = goExpr ce || any go ss
    goCase (SwitchDefault _ ss) = any go ss

data HookHistory = NoHooks | GetSeen | SetSeen | GetAndSetSeen

stepHook :: HookType -> HookHistory -> Either HookType HookHistory
stepHook HookGet NoHooks = Right GetSeen
stepHook HookGet SetSeen = Right GetAndSetSeen
stepHook HookGet _ = Left HookGet
stepHook HookSet NoHooks = Right SetSeen
stepHook HookSet GetSeen = Right GetAndSetSeen
stepHook HookSet _ = Left HookSet

-- | PHP 8.4 Property Hook: get => expr; or set(Type $v) { ... }
--
-- A hook takes no visibility modifier of its own; asymmetric visibility
-- belongs to the enclosing property declaration.
parsePropertyHook :: Parser (PropertyHook Span)
parsePropertyHook = withSpan $ do
  attrs <- parseAttributes
  isFinal <- (True <$ keyword "final") <|> pure False
  byRef <- (True <$ symbol "&") <|> pure False
  hookT <- (HookGet <$ keyword "get") <|> (HookSet <$ keyword "set")
  when (byRef && hookT == HookSet) $
    M.fancyFailure (S.singleton (M.ErrorFail "Only get property hooks may return by reference"))
  mParam <- if hookT == HookSet
    then optional (parens parseHookParam)
    else pure Nothing
  body <- Flow.withMethodScope parseHookBody
  pure (\sp -> PropertyHook sp attrs isFinal byRef hookT mParam body)
  where
    parseHookParam = do
      typ <- optional parseType
      var <- variableName
      when (isThisVarName var) $
        fail "Cannot use $this as parameter"
      pure (var, typ)

    parseHookBody =
      (do
        _ <- symbol "=>"
        expr <- parseExpr
        _ <- semi
        pure (HookExpr expr))
      <|> (HookBlock <$> braces parseMixedBody)
      <|> (HookAbstract <$ semi)

-- | Trait usage inside class.
parseTraitUse :: Parser (TraitUse Span)
parseTraitUse = withSpan $ do
  keyword_ "use"
  names <- qualifiedName `M.sepBy1` comma
  hasAdaptations <- (True <$ lookAhead (symbol "{")) <|> pure False
  if hasAdaptations
    then do
      adaptations <- braces (M.many parseTraitAdaptation)
      pure (\sp -> TraitUse sp names adaptations)
    else do
      _ <- semi
      pure (\sp -> TraitUse sp names [])

parseTraitAdaptation :: Parser (TraitAdaptation Span)
parseTraitAdaptation = parsePrecedence <|> parseAlias
  where
    parsePrecedence = withSpan $ M.try $ do
      trait <- qualifiedName
      _ <- doubleColon
      method <- semiReservedIdentifier
      keyword_ "insteadof"
      otherTraits <- qualifiedName `M.sepBy1` comma
      _ <- semi
      pure (\sp -> TraitPrecedence sp trait method otherTraits)

    parseAlias = withSpan $ do
      mTrait <- optional (M.try (qualifiedName <* doubleColon))
      method <- semiReservedIdentifier
      keyword_ "as"
      (vis, mNewName) <-
        ((\v n -> (Just v, n)) <$> parseVisibility <*> optional semiReservedIdentifier)
        <|> ((\n -> (Nothing, Just n)) <$> traitAliasIdentifier)
      _ <- semi
      pure (\sp -> TraitAlias sp mTrait method vis mNewName)

    -- Without a leading visibility modifier, PHP parses member modifiers as
    -- modifiers rather than method names, rejecting non-visibility modifiers.
    traitAliasIdentifier = M.label "identifier" $ lexeme $ withSpan $ M.try $ do
      tok <- rawIdentifier
      if T.toLower tok `elem` ["abstract", "final", "private", "protected", "public", "readonly", "static"]
        then M.empty
        else pure (\sp -> Ident sp tok)

-- | Enum Case.
parseEnumCase :: Parser (EnumCase Span)
parseEnumCase = withSpan $ do
  attrs <- parseAttributes
  keyword_ "case"
  -- PHP permits semi-reserved keywords such as `new` as enum case names.
  name <- classConstantIdentifier
  mVal <- optional (symbol "=" *> parseExpr)
  _ <- semi
  pure (\sp -> EnumCase sp attrs name mVal)

-- | Class declaration.
parseClass :: Parser (Stmt Span)
parseClass = withSpan $ do
  (attrs, modif) <- M.try $ do
    attrs <- parseAttributes
    modif <- parseClassModifier
    keyword_ "class"
    pure (attrs, modif)
  name@(Ident _ className) <- declarationIdentifier
  mExtends <- optional (keyword "extends" *> qualifiedName)
  impls <- (keyword "implements" *> (qualifiedName `M.sepBy1` comma)) <|> pure []
  let ctx = ClassContext className (classReadonly modif) (classAbstract modif)
      parent = maybe Flow.ParentAbsent (const Flow.ParentDeferred) mExtends
  members <- braces (Flow.withClassScope parent (M.many (parseClassMemberInContext ctx)))
  checkPromotedPropertyCollision members
  pure (\sp -> StmtClass sp (ClassDecl sp attrs modif name mExtends impls members))

checkPromotedPropertyCollision :: [ClassMember a] -> Parser ()
checkPromotedPropertyCollision members = case findPromotedPropertyCollision members of
  Just name -> M.fancyFailure (S.singleton (M.ErrorFail ("Cannot redeclare property $" <> T.unpack name)))
  Nothing -> pure ()

-- | Interface declaration.
parseInterface :: Parser (Stmt Span)
parseInterface = withSpan $ do
  attrs <- M.try (parseAttributes <* keyword_ "interface")
  name@(Ident _ ifaceName) <- declarationIdentifier
  extends <- (keyword "extends" *> (qualifiedName `M.sepBy1` comma)) <|> pure []
  members <- braces (Flow.withClassScope Flow.ParentDeferred (M.many (parseClassMemberInContext (InterfaceContext ifaceName))))
  pure (\sp -> StmtInterface sp (InterfaceDecl sp attrs name extends members))

-- | Trait declaration.
parseTrait :: Parser (Stmt Span)
parseTrait = withSpan $ do
  attrs <- M.try (parseAttributes <* keyword_ "trait")
  name@(Ident _ traitNameText) <- declarationIdentifier
  members <- braces (Flow.withClassScope Flow.ParentDeferred (M.many (parseClassMemberInContext (TraitContext traitNameText))))
  checkPromotedPropertyCollision members
  pure (\sp -> StmtTrait sp (TraitDecl sp attrs name members))

-- | Enum declaration (pure or backed).
parseEnum :: Parser (Stmt Span)
parseEnum = withSpan $ do
  attrs <- M.try (parseAttributes <* keyword_ "enum")
  name@(Ident _ enumName) <- declarationIdentifier
  mBacked <- optional (colon *> parseEnumBackingType)
  impls <- (keyword "implements" *> (qualifiedName `M.sepBy1` comma)) <|> pure []
  let ctx = EnumContext enumName (isJust mBacked)
  members <- braces (Flow.withClassScope Flow.ParentAbsent (M.many (parseClassMemberInContext ctx)))
  pure (\sp -> StmtEnum sp (EnumDecl sp attrs name mBacked impls members))

-- | Backed enums must be backed by @int@ or @string@; PHP identifiers match case-insensitively.
parseEnumBackingType :: Parser (Type Span)
parseEnumBackingType = M.label "enum backing type" $ lexeme $ withSpan $ M.try $ do
  tok <- rawIdentifier
  if T.toLower tok `elem` ["int", "string"]
    then pure (\sp -> SimpleType sp (QualifiedName sp NameUnqualified [tok]))
    else M.empty
