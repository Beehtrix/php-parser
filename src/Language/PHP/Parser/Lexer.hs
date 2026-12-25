{-# LANGUAGE OverloadedStrings #-}

module Language.PHP.Parser.Lexer
  ( Parser
  , LexerState
  , NamespaceForm (..)
  , initialLexerState
  , runPHPParser
  , withStatement
  , markScriptStatement
  , atScriptStart
  , markNonDeclareContent
  , markNamespaceBlockingContent
  , enterNamespace
  , noteCloseTagTerminator
  , consumeCloseTag
  , lookAhead
  , inDeclarePrologue
  , spanned
  , withSpan
  , withSuppressedParamDefaultCheck
  , paramDefaultCheckSuppressed
  , getCurrentNamespace
  , setCurrentNamespace
  , toSourcePos
  -- * Whitespace, Comments, Trivia
  , sc
  , scNoNewline
  , phpCodeWhitespace1
  , takeTrivia
  , recordTrivia
  , moveTrivia
  , lexeme
  , symbol
  , parens
  , braces
  , brackets
  , semi
  , comma
  , colon
  , doubleColon
  -- * Identifiers & Variables
  , identifier
  , declarationIdentifier
  , semiReservedIdentifier
  , classConstantIdentifier
  , rawIdentifier
  , variableName
  , qualifiedName
  , namespaceName
  , isReservedClassName
  , reservedClassNames
  -- * Keywords
  , keyword
  , keyword_
  , isKeyword
  -- * Literals
  , literalInt
  , literalFloat
  , literalString
  , literalHeredocOrNowdoc
  , shellExecParts
  ) where

import Control.Applicative (Alternative (..), optional)
import Control.Monad (void, when)
import Control.Monad.State.Strict (State, runState, get, modify', put)
import Data.Char (digitToInt, isAlpha, isAlphaNum, isDigit, isHexDigit)
import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import qualified Data.Set as S
import Data.Text (Text)
import qualified Data.Text as T
import Data.Void (Void)
import qualified Text.Megaparsec as M hiding (lookAhead)
import qualified Text.Megaparsec as Raw (lookAhead)
import qualified Text.Megaparsec.Char as C
import qualified Text.Megaparsec.Char.Lexer as L

import Language.PHP.AST
import Language.PHP.Parser.Name (qualifiedNameBody)
import Language.PHP.Parser.State (LexerState, NamespaceForm (..), initialLexerState)
import qualified Language.PHP.Parser.State as Session
import Language.PHP.Span (Span, SourcePos (..), combineSpans, mkSpan)

type Parser = M.ParsecT Void Text (State LexerState)

-- | Run a parser with initial state.
runPHPParser :: Parser a -> FilePath -> Text -> Either (M.ParseErrorBundle Text Void) (a, Map.Map Span [Trivia])
runPHPParser p file input =
  let (res, st) = runState (M.runParserT (spanned p <* M.eof) file input) initialLexerState
  in case res of
    Left err -> Left err
    Right (_, val) -> Right (val, Session.triviaBySpan st)

-- | Run a statement parser with the script-position context it had when the
-- statement began.  Nested statements never count as the script's first
-- statement, even when they occur while parsing the first top-level one.
withStatement :: Parser a -> Parser a
withStatement p = do
  original <- get
  let (entry, entered) = Session.beginStatement original
  put entered
  result <- M.observing p
  case result of
    Left err -> put original *> M.parseError err
    Right value -> do
      modify' (Session.leaveStatement entry)
      pure value

-- | Mark content that precedes a later declaration in the script.
markScriptStatement :: Parser ()
markScriptStatement = modify' Session.markScriptStatement

-- | Whether the statement currently being parsed is the script's first one.
atScriptStart :: Parser Bool
atScriptStart = Session.atScriptStart <$> get

-- | Mark non-declare content between top-level statements.
markNonDeclareContent :: Parser ()
markNonDeclareContent = modify' Session.markNonDeclareContent

-- | Mark content that prevents a later first namespace declaration.
markNamespaceBlockingContent :: Parser ()
markNamespaceBlockingContent = modify' Session.markNamespaceBlockingContent

-- | Validate and record a namespace before parsing its body.
enterNamespace :: NamespaceForm -> Parser ()
enterNamespace form = do
  st <- get
  case Session.enterNamespace form st of
    Left Session.NamespaceTooLate ->
      fail "Namespace declaration statement has to be the very first statement or after any declare call in the script"
    Left Session.NamespaceFormsMixed ->
      fail "Cannot mix bracketed namespace declarations with unbracketed namespace declarations"
    Right next -> put next

-- | Claim the upcoming close tag as this statement's terminator.
noteCloseTagTerminator :: Parser ()
noteCloseTagTerminator = modify' Session.noteCloseTagTerminator

-- | Consume a close tag's claim and record its script-position effects.
consumeCloseTag :: Parser ()
consumeCloseTag = modify' Session.consumeCloseTag

-- | Whether this top-level declaration is still in the declare prologue.
inDeclarePrologue :: Parser Bool
inDeclarePrologue = Session.inDeclarePrologue <$> get

-- | Inspect input without retaining session effects on success or failure.
-- Megaparsec still owns input rollback and failure commitment.
lookAhead :: Parser a -> Parser a
lookAhead p = do
  original <- get
  result <- M.observing (Raw.lookAhead p)
  put original
  either M.parseError pure result

toSourcePos :: M.SourcePos -> Int -> Language.PHP.Span.SourcePos
toSourcePos sp offset = Language.PHP.Span.SourcePos
  { posFile   = M.sourceName sp
  , posLine   = M.unPos (M.sourceLine sp)
  , posColumn = M.unPos (M.sourceColumn sp)
  , posOffset = offset
  }

sourcePosHere :: Parser Language.PHP.Span.SourcePos
sourcePosHere = toSourcePos <$> M.getSourcePos <*> M.getOffset

-- | End at the last token only while still at its trailing-trivia boundary.
-- Raw parsers can advance without calling 'sc'; speculative parsers can leave
-- state ahead of a rewound input position. Neither may reuse that endpoint.
spanEndHere :: SourcePos -> Parser SourcePos
spanEndHere start = do
  here <- sourcePosHere
  st <- get
  pure (Session.spanEndpoint start here st)

-- | Run a parser and record its source span.
spanned :: Parser a -> Parser (Span, a)
spanned p = do
  start <- sourcePosHere
  res <- p
  end <- spanEndHere start
  pure (mkSpan start end, res)

-- | Wrap a parser that expects a Span.
withSpan :: Parser (Span -> a) -> Parser a
withSpan p = do
  start <- sourcePosHere
  original <- get
  leading <- takeTrivia
  result <- M.observing $ do
    f <- p
    end <- spanEndHere start
    pure (f, end)
  case result of
    Left err -> do
      put original
      M.parseError err
    Right (f, end) -> do
      let span' = mkSpan start end
      recordTrivia span' leading
      pure (f span')

-- | Parse an initializer expression while deferring nested parameter-default
-- and member-initializer closure validation to the caller. Used by parameter,
-- property and class-constant initializers so a closure in a folded-away
-- constant branch does not register an error before pruning.
withSuppressedParamDefaultCheck :: Parser a -> Parser a
withSuppressedParamDefaultCheck p = do
  st <- get
  let previous = Session.suppressParamDefaultCheck st
  put (Session.setSuppressParamDefaultCheck True st)
  result <- M.observing p
  modify' (Session.setSuppressParamDefaultCheck previous)
  either M.parseError pure result

-- | Whether nested parameter-default validation is currently suppressed.
paramDefaultCheckSuppressed :: Parser Bool
paramDefaultCheckSuppressed = Session.suppressParamDefaultCheck <$> get

-- | The active namespace body, or 'Nothing' in global code.
getCurrentNamespace :: Parser (Maybe Text)
getCurrentNamespace = Session.currentNamespace <$> get

-- | Set the active namespace for the statements that follow.
setCurrentNamespace :: Maybe Text -> Parser ()
setCurrentNamespace namespace = modify' (Session.setCurrentNamespace namespace)

-- | Take all accumulated trivia and reset the trivia buffer.
takeTrivia :: Parser [Trivia]
takeTrivia = do
  st <- get
  let (pending, next) = Session.takeTrivia st
  put next
  pure pending

-- | Attach trivia to the node with the given span.
recordTrivia :: Span -> [Trivia] -> Parser ()
recordTrivia sp triv = modify' (Session.recordTrivia sp triv)

-- | Re-key the trivia recorded for one span, for a node whose span widens.
moveTrivia :: Span -> Span -> Parser ()
moveTrivia from to = modify' (Session.moveTrivia from to)

addTrivia :: Trivia -> Parser ()
addTrivia t = modify' (Session.addTrivia t)

-- | Space and comment consumer.
sc :: Parser ()
sc = trailingTrivia $ L.space
  phpCodeWhitespace
  (lineComment <|> hashComment)
  blockOrDocComment

-- | Space consumer without consuming newlines.
scNoNewline :: Parser ()
scNoNewline = trailingTrivia $ L.space
  (void (M.satisfy (\c -> c == ' ' || c == '\t' || c == '\r')))
  (lineComment <|> hashComment)
  blockOrDocComment

-- | Remember the token boundary before consuming trivia, and the input
-- position afterwards. Repeated space consumers must not turn trivia into
-- part of the preceding token.
trailingTrivia :: Parser () -> Parser ()
trailingTrivia p = do
  before <- sourcePosHere
  st <- get
  let end = Session.tokenEndBeforeTrivia before st
  p
  after <- sourcePosHere
  modify' (Session.finishTrailingTrivia end after)

-- | PHP's code whitespace is deliberately narrower than 'Data.Char.isSpace'.
-- Keep vertical tab for the lexer behaviour already supported by this parser,
-- but do not admit form feed or unrelated Unicode whitespace.
phpCodeWhitespace :: Parser ()
phpCodeWhitespace = void (M.satisfy isPHPCodeWhitespace)

-- | Parse one or more PHP code-whitespace characters.
phpCodeWhitespace1 :: Parser ()
phpCodeWhitespace1 = void (some (M.satisfy isPHPCodeWhitespace))

isPHPCodeWhitespace :: Char -> Bool
isPHPCodeWhitespace c = c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\v'

lineComment :: Parser ()
lineComment = do
  _ <- C.string "//"
  txt <- lineCommentText
  addTrivia (CommentLine txt)

hashComment :: Parser ()
hashComment = M.try $ do
  _ <- C.char '#'
  _ <- M.notFollowedBy (C.char '[')
  txt <- lineCommentText
  addTrivia (CommentLine txt)

-- | The body of a @//@ or @#@ comment. PHP ends a line comment at a newline
-- /or/ at a close tag, whichever comes first: in @// c ?>tail@ the comment is
-- @ c @ and the @?>@ still closes the PHP block. The close tag is left
-- unconsumed for the statement parser. Block comments keep the older
-- behaviour: they only end at @*/@.
lineCommentText :: Parser Text
lineCommentText = go
  where
    go = do
      chunk <- M.takeWhileP (Just "comment text") (\c -> c /= '\n' && c /= '?')
      atCloseTag <- (True <$ lookAhead (C.string "?>")) <|> pure False
      if atCloseTag
        then pure chunk
        else do
          mQuestion <- optional (C.char '?')
          case mQuestion of
            Nothing -> pure chunk
            Just _ -> ((chunk <> "?") <>) <$> go

blockOrDocComment :: Parser ()
blockOrDocComment = do
  _ <- C.string "/*"
  isDoc <- (True <$ M.try (C.char '*' <* M.notFollowedBy (C.char '/'))) <|> pure False
  txt <- takeUntilClose
  if isDoc
    then addTrivia (DocBlock (T.pack txt))
    else addTrivia (CommentBlock (T.pack txt))
  where
    takeUntilClose = do
      isEnd <- (True <$ C.string "*/") <|> pure False
      if isEnd
        then pure []
        else do
          c <- M.anySingle
          (c :) <$> takeUntilClose

lexeme :: Parser a -> Parser a
lexeme = L.lexeme sc

symbol :: Text -> Parser Text
symbol = L.symbol sc

parens :: Parser a -> Parser a
parens = M.between (symbol "(") (symbol ")")

braces :: Parser a -> Parser a
braces = M.between (symbol "{") (symbol "}")

brackets :: Parser a -> Parser a
brackets = M.between (symbol "[") (symbol "]")

semi :: Parser Text
semi = symbol ";"

comma :: Parser Text
comma = symbol ","

colon :: Parser Text
colon = symbol ":"

doubleColon :: Parser Text
doubleColon = symbol "::"

-- | Identifiers in PHP: [a-zA-Z_\x80-\xff][a-zA-Z0-9_\x80-\xff]*
rawIdentifier :: Parser Text
rawIdentifier = M.label "identifier" $ do
  first <- M.satisfy (\c -> isAlpha c || c == '_' || c >= '\x80')
  rest <- M.takeWhileP Nothing (\c -> isAlphaNum c || c == '_' || c >= '\x80')
  pure (T.cons first rest)

-- | Case-insensitive keyword matcher.
keyword :: Text -> Parser Text
keyword kw = M.label (T.unpack kw) $ lexeme $ M.try $ do
  tok <- rawIdentifier
  if T.toLower tok == T.toLower kw
    then pure tok
    else M.empty

keyword_ :: Text -> Parser ()
keyword_ = void . keyword

-- | Check if text is a PHP keyword.
isKeyword :: Text -> Bool
isKeyword w = T.toLower w `elem` phpKeywords

phpKeywords :: [Text]
phpKeywords =
  [ "abstract", "and", "array", "as", "break", "callable", "case", "catch", "class"
  , "clone", "const", "continue", "declare", "default", "die", "do", "echo", "else"
  , "elseif", "empty", "enddeclare", "endfor", "endforeach", "endif", "endswitch"
  , "endwhile", "eval", "exit", "extends", "final", "finally", "fn", "for", "foreach"
  , "function", "global", "goto", "if", "implements", "include", "include_once"
  , "instanceof", "insteadof", "interface", "isset", "list", "match", "namespace"
  , "new", "or", "print", "private", "protected", "public", "readonly", "require"
  , "require_once", "return", "static", "switch", "throw", "trait", "try", "unset"
  , "use", "var", "while", "xor", "yield"
  ]

-- | Check if text is a reserved class-like declaration name.
-- PHP disallows built-in types, literal names, and contextual names as class,
-- interface, trait, or enum names.
isReservedClassName :: Text -> Bool
isReservedClassName w = T.toLower w `elem` reservedClassNames

-- | List of names reserved by PHP as class, interface, trait, or enum declaration identifiers.
reservedClassNames :: [Text]
reservedClassNames =
  [ -- Built-in type names
    "int"
  , "float"
  , "bool"
  , "string"
  , "void"
  , "iterable"
  , "object"
  , "mixed"
  , "never"
  , "array"
  , "callable"
    -- Literal names
  , "true"
  , "false"
  , "null"
    -- Contextual names
  , "self"
  , "parent"
  , "static"
  ]

-- | Non-keyword identifier.
identifier :: Parser (Ident Span)
identifier = M.label "identifier" $ lexeme $ withSpan $ M.try $ do
  tok <- rawIdentifier
  if isKeyword tok
    then M.empty
    else pure (\sp -> Ident sp tok)

-- | Identifier for class, interface, trait, and enum declarations.
-- PHP disallows keywords as well as reserved type, literal, and contextual names.
declarationIdentifier :: Parser (Ident Span)
declarationIdentifier = M.label "identifier" $ lexeme $ withSpan $ M.try $ do
  tok <- rawIdentifier
  if isKeyword tok || isReservedClassName tok
    then M.empty
    else pure (\sp -> Ident sp tok)

-- | Identifier in a method-name position, where PHP allows every
-- semi-reserved keyword, @class@ included.
semiReservedIdentifier :: Parser (Ident Span)
semiReservedIdentifier = M.label "identifier" $ lexeme $ withSpan $ M.try $ do
  tok <- rawIdentifier
  pure (\sp -> Ident sp tok)

-- | Identifier naming a class constant or enum case. PHP allows semi-reserved
-- keywords here too, except @class@, which is reserved for @Foo::class@.
classConstantIdentifier :: Parser (Ident Span)
classConstantIdentifier = M.label "identifier" $ lexeme $ withSpan $ M.try $ do
  tok <- rawIdentifier
  if T.toLower tok == "class"
    then M.empty
    else pure (\sp -> Ident sp tok)

-- | Variable name without '$'.
variableName :: Parser (VarName Span)
variableName = M.label "variable" $ lexeme $ withSpan $ do
  _ <- C.char '$'
  name <- rawIdentifier
  pure (\sp -> VarName sp name)

-- | Qualified name (e.g. \Foo\Bar, Foo\Bar, namespace\Bar).
qualifiedName :: Parser (QualifiedName Span)
qualifiedName = M.label "qualified name" $ lexeme $ withSpan $ M.try $
  qualifiedNameBody rawIdentifier $ \kind first ->
    kind /= NameUnqualified || not (isKeyword first)

-- | Namespace name in a namespace declaration. PHP allows any keyword as a
-- namespace segment, including a sole unqualified keyword such as @list@,
-- but forbids @namespace@ itself as the namespace name (Issue #427).
namespaceName :: Parser (QualifiedName Span)
namespaceName = M.label "namespace name" $ lexeme $ withSpan $ M.try $
  qualifiedNameBody rawIdentifier $ \kind first ->
    kind /= NameUnqualified || T.toLower first /= "namespace"

-- | Numeric literals: supports decimal, hex 0x, octal 0o/0, binary 0b, and underscores.
literalInt :: Parser (Literal Span)
literalInt = M.label "integer" $ lexeme $ withSpan $ M.try $ do
  (val, raw) <- parseNumber
  pure (\sp -> LitInt sp val raw)
  where
    parseNumber = parseHex <|> parseBin <|> parseExplicitOctal <|> parseDecOrLegacyOctal

    parseHex = do
      pfx <- M.try (C.char '0' *> (C.char 'x' <|> C.char 'X'))
      digits <- underscoreDigits1 HexBase
      let raw = T.pack ['0', pfx] <> digits
      let val = readHexStr (T.filter (/= '_') digits)
      pure (val, raw)

    parseBin = do
      pfx <- M.try (C.char '0' *> (C.char 'b' <|> C.char 'B'))
      digits <- underscoreDigits1 BinaryBase
      let raw = T.pack ['0', pfx] <> digits
      let val = readBinStr (T.filter (/= '_') digits)
      pure (val, raw)

    parseExplicitOctal = do
      pfx <- M.try (C.char '0' *> (C.char 'o' <|> C.char 'O'))
      digits <- underscoreDigits1 OctalBase
      let raw = T.pack ['0', pfx] <> digits
      let val = readOctStr (T.filter (/= '_') digits)
      pure (val, raw)

    parseDecOrLegacyOctal = do
      raw <- underscoreDigits1 DecimalBase
      let d0 = T.head raw
      let rest = T.tail raw
      let clean = T.filter (/= '_') raw
      -- Check if float follows (decimal point or exponent)
      isFloat <- (True <$ lookAhead (C.char '.' <|> C.char 'e' <|> C.char 'E')) <|> pure False
      -- A leading zero makes an integer octal, so 8 and 9 are invalid there
      -- (PHP: "Invalid numeric literal"); as a float's integer part they are fine.
      if isFloat
        then M.empty
        else if d0 == '0' && not (T.null rest)
          then if T.all (baseDigit OctalBase) clean
            then pure (readOctStr clean, raw)
            else fail ("Invalid numeric literal " ++ T.unpack raw)
          else pure (read (T.unpack clean), raw)

    readHexStr s = case reads ("0x" ++ T.unpack s) of
      [(v, "")] -> v
      _ -> 0

    readOctStr s = case reads ("0o" ++ T.unpack s) of
      [(v, "")] -> v
      _ -> 0

    readBinStr s = T.foldl' (\acc c -> acc * 2 + if c == '1' then 1 else 0) 0 s

data NumericBase = DecimalBase | HexBase | OctalBase | BinaryBase

baseDigit :: NumericBase -> Char -> Bool
baseDigit = \case
  DecimalBase -> isDigit
  HexBase -> isHexDigit
  OctalBase -> \c -> c >= '0' && c <= '7'
  BinaryBase -> \c -> c == '0' || c == '1'

underscoreDigits :: NumericBase -> Parser Text
underscoreDigits base = maybe "" id <$> optional (underscoreDigits1 base)

underscoreDigits1 :: NumericBase -> Parser Text
underscoreDigits1 base = do
  c <- M.satisfy (baseDigit base)
  let digit = M.satisfy (baseDigit base)
      charP = digit <|> (C.char '_' <* lookAhead digit)
  rest <- many charP
  pure (T.pack (c : rest))

-- | Float literals: decimal point, exponent, underscores.
literalFloat :: Parser (Literal Span)
literalFloat = M.label "float" $ lexeme $ withSpan $ M.try $ do
  raw <- parseRawFloat
  let clean = T.filter (/= '_') raw
  -- Haskell's `reads` needs digits on at least one side of a decimal point,
  -- so pad a mantissa whose last digit before the exponent (or EOF) is a dot.
  let (mantissa, expPart) = T.break (\c -> c == 'e' || c == 'E') clean
      padSuffix = if "." `T.isSuffixOf` mantissa then mantissa <> "0" else mantissa
      readStr =
        (if "." `T.isPrefixOf` padSuffix then ("0" <>) else id) padSuffix <> expPart
  let val = case reads (T.unpack readStr) of
        [(v, "")] -> v
        _ -> 0.0
  pure (\sp -> LitFloat sp val raw)
  where
    parseRawFloat = do
      d1 <- underscoreDigits DecimalBase
      hasDot <- (True <$ C.char '.') <|> pure False
      if hasDot
        then do
          d2 <- underscoreDigits DecimalBase
          when (T.null d1 && T.null d2) M.empty
          mExp <- optional parseExp
          pure (d1 <> "." <> d2 <> maybe "" id mExp)
        else do
          when (T.null d1) M.empty
          expPart <- parseExp
          pure (d1 <> expPart)

    parseExp = do
      e <- C.char 'e' <|> C.char 'E'
      sgn <- optional (C.char '+' <|> C.char '-')
      digits <- underscoreDigits1 DecimalBase
      pure (T.cons e (maybe T.empty T.singleton sgn) <> digits)

data InterpolationContext = DoubleQuotedText | BacktickText | HeredocLine

-- | Decode the escapes of an interpolating string whose own quote, if any, is
-- @quote@: an escaped quote is the quote itself.
decodeEscapes :: Maybe Char -> Text -> Text
decodeEscapes quote = T.concat . go
  where
    go input = case T.uncons input of
      Nothing -> []
      Just ('\\', rest) ->
        let (body, remaining) = takeEscapeBody rest
        in decodeEscapeBody body : go remaining
      Just (c, rest) -> T.singleton c : go rest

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
      "n" -> "\n"
      "r" -> "\r"
      "t" -> "\t"
      "v" -> "\v"
      "e" -> "\ESC"
      "f" -> "\f"
      "\\" -> "\\"
      "$" -> "$"
      _ | Just q <- quote, body == T.singleton q -> body
      _
        | Just value <- bracedUnicodeValue body -> T.singleton (toEnum value)
        | not (T.null body) && T.all isOctalDigit body -> numericEscape 8 body
        | T.length body >= 2 && T.head body == 'x' && T.all isHexDigit (T.tail body) ->
            numericEscape 16 (T.tail body)
        | otherwise -> "\\" <> body

    bracedUnicodeValue body
      | T.length body >= 4
      , T.take 2 body == "u{"
      , T.last body == '}' = unicodeCodepoint (T.drop 2 (T.init body))
      | otherwise = Nothing

    numericEscape base digits =
      let value = T.foldl' (\acc digit -> acc * base + digitToInt digit) 0 digits
      in T.singleton (toEnum (value `mod` 256))

    isOctalDigit c = c >= '0' && c <= '7'

-- | String literals: single-quoted (raw) or double-quoted (with variable
-- interpolation). The parser for complex-syntax @{$expr}@ bodies is passed in
-- to avoid a module cycle with the expression parser.
literalString :: Parser (Expr Span) -> Parser (Literal Span)
literalString parseInterpExpr = M.label "string" $ lexeme $ withSpan $ singleQuoted <|> doubleQuoted
  where
    -- The binary prefix @b@ / @B@ (Issue #143) is a syntax alias for an
    -- ordinary string literal, so it contributes nothing but its own
    -- characters to the raw text. It must abut the quote: @M.try@ keeps a bare
    -- @b@ identifier available to the alternatives that follow.
    openQuote q = M.try (optional (C.char 'b' <|> C.char 'B') *> C.char q)

    singleQuoted = do
      (raw, val) <- M.match $ do
        _ <- openQuote '\''
        content <- many singleChar
        _ <- C.char '\''
        pure content
      pure (\sp -> LitString sp (T.pack val) raw)

    singleChar =
      M.try (C.string "\\'" *> pure '\'')
      <|> M.try (C.string "\\\\" *> pure '\\')
      <|> M.satisfy (/= '\'')

    doubleQuoted = do
      (raw, parts) <- M.match $
        openQuote '"'
          *> interpolatedParts parseInterpExpr DoubleQuotedText
          <* C.char '"'
      pure $ \sp -> case [e | StrExpr e <- parts] of
        [] -> LitString sp (T.concat [t | StrLit t <- parts]) raw
        _  -> LitInterpolated sp parts

-- | The backtick execution operator: the parts of the command between the
-- backticks, which interpolate as a double-quoted string does. The parser for
-- complex-syntax @{$expr}@ bodies is passed in, as for 'literalString'.
shellExecParts :: Parser (Expr Span) -> Parser [StringPart Span]
shellExecParts parseInterpExpr = M.label "backtick command" $ lexeme $
  C.char '`'
    *> interpolatedParts parseInterpExpr BacktickText
    <* C.char '`'

interpolatedParts
  :: Parser (Expr Span) -> InterpolationContext -> Parser [StringPart Span]
interpolatedParts parseInterpExpr context = mergeLiterals <$> many part
  where
    (delimiter, quote) = case context of
      DoubleQuotedText -> ('"', Just '"')
      BacktickText -> ('`', Just '`')
      HeredocLine -> ('\n', Nothing)
    stop = (== delimiter)
    decode = decodeEscapes quote

    -- One chunk of content: an interpolated expression, or literal text. A
    -- failed interpolation attempt backtracks into literal text, so unmatched
    -- @{@ and stray @$@ stay ordinary characters.
    part =
      (StrExpr <$> (interpolatedExpr <|> dollarBraceInterp <|> simpleInterp))
      <|> literalRun
      <|> strayDollar
      <|> strayBrace

    interpolatedExpr = do
      _ <- M.try (C.char '{' *> lookAhead (C.char '$'))
      e <- parseInterpExpr
      if interpolationVariable e then pure () else fail "expected interpolation variable"
      _ <- C.char '}'
      pure e

    interpolationVariable e = case e of
      ExprVar {} -> True
      ExprArrayAccess _ base (Just _) -> interpolationChain base
      ExprPropertyFetch _ base _ -> interpolationChain base
      ExprNullsafePropertyFetch _ base _ -> interpolationChain base
      ExprCall _ base _ -> interpolationChain base
      ExprMethodCall _ base _ _ -> interpolationChain base
      ExprNullsafeMethodCall _ base _ _ -> interpolationChain base
      ExprStaticPropertyFetch {} -> True
      ExprDynamicStaticPropertyFetch {} -> True
      ExprStaticCall {} -> True
      _ -> False
    interpolationChain e = case e of
      ExprClassConstFetch {} -> True
      _ -> interpolationVariable e

    dollarBraceInterp = do
      start <- sourcePosHere
      _ <- M.try (C.string "${")
      simple <- optional (M.try (lookAhead (rawIdentifier *> (void (C.char '}') <|> void (C.char '[')))))
      e <- case simple of
        Just _ -> do
          (nameSp, name) <- spanned rawIdentifier
          let var = ExprVar nameSp (SimpleVar nameSp (VarName nameSp name))
          mIndex <- optional $ do
            _ <- C.char '['
            sc
            key <- parseInterpExpr
            (endSp, _) <- spanned (C.char ']')
            sc
            pure (ExprArrayAccess (combineSpans nameSp endSp) var (Just key))
          pure (maybe var id mIndex)
        Nothing -> do
          sc
          inner <- parseInterpExpr
          end <- sourcePosHere
          let sp = mkSpan start end
          pure (ExprVar sp (DynamicVar sp inner))
      _ <- C.char '}'
      pure e

    -- Simple syntax: @$name@ followed by at most one @->prop@ or @[key]@
    -- dereference, matching PHP's greedy scan of the variable expression. A
    -- @->@ without a property name stays literal; once @[@ opens a subscript,
    -- the key and @]@ are required, as in PHP.
    simpleInterp = do
      (sp, name) <- M.try (spanned (C.char '$' *> rawIdentifier))
      let var = ExprVar sp (SimpleVar sp (VarName sp name))
      simpleStep sp var <|> pure var

    simpleStep sp base = propStep <|> subscriptStep
      where
        propStep = M.try $ do
          _ <- C.string "->"
          (idSp, prop) <- spanned rawIdentifier
          pure (ExprPropertyFetch (combineSpans sp idSp) base (MemberIdent (Ident idSp prop)))
        subscriptStep = do
          _ <- C.char '['
          (_, key) <- spanned subscriptKey
          (endSp, _) <- spanned (C.char ']')
          pure (ExprArrayAccess (combineSpans sp endSp) base (Just key))

    -- Subscript keys in simple syntax: a variable, or a run of identifier
    -- characters — plain decimal digits give an integer key, anything else
    -- (including @0x1F@) is taken as a string, as in PHP. A leading @-@ is
    -- allowed before a number only: @-1@ is the integer @-1@, shaped like the
    -- braced form's unary minus, while a non-canonical number such as @-0@ or
    -- @-0x1F@ stays the string key PHP makes of it (Issue #235).
    subscriptKey =
      varKey <|> negativeKey <|> wordKey
      where
        varKey = do
          (sp, name) <- spanned (C.char '$' *> rawIdentifier)
          pure (ExprVar sp (SimpleVar sp (VarName sp name)))
        negativeKey = do
          (minusSp, _) <- spanned (C.char '-')
          (sp, tok) <- spanned (lookAhead (M.satisfy isDigit) *> word)
          let whole = combineSpans minusSp sp
          pure $
            if T.all isDigit tok && T.head tok /= '0'
              then ExprUnary whole OpUnaryMinus (ExprLit sp (LitInt sp (read (T.unpack tok)) tok))
              else ExprLit whole (LitString whole ("-" <> tok) ("-" <> tok))
        wordKey = do
          (sp, tok) <- spanned word
          pure $
            if T.all isDigit tok
              then ExprLit sp (LitInt sp (read (T.unpack tok)) tok)
              else ExprLit sp (LitString sp tok tok)
        word = do
          c <- M.satisfy (\x -> isAlphaNum x || x == '_' || x >= '\x80')
          rest <- M.takeWhileP Nothing (\x -> isAlphaNum x || x == '_' || x >= '\x80')
          pure (T.cons c rest)

    -- A run of ordinary characters. Dollars, braces, backslashes and stop
    -- characters end the run; a dollar or brace at which interpolation just
    -- failed becomes a one-character literal part below, so the surrounding
    -- 'many' retries interpolation at the next character.
    literalRun = StrLit . T.concat <$> some litCh

    litCh =
      escapedText
      <|> T.singleton <$> M.satisfy (\c -> not (stop c) && c /= '\\' && c /= '$' && c /= '{')

    -- Stray characters that look like interpolation starts but did not parse
    -- as one: a trailing @$@, @$@ before a non-identifier char, or an
    -- unmatched @{@. Consumed one at a time so later interpolations still get
    -- their chance.
    strayDollar = StrLit . T.singleton <$> C.char '$'

    strayBrace = StrLit . T.singleton <$> C.char '{'

    -- An escape never swallows a line break, which ends a heredoc line; a
    -- backslash before one is literal, as it is in PHP.
    escapedText = do
      _ <- C.char '\\'
      body <- M.try octalBody <|> M.try hexBody <|> unicodeBody <|> (T.singleton <$> M.satisfy (/= '\n')) <|> pure T.empty
      pure (decode (T.cons '\\' body))

    unicodeBody = do
      _ <- M.try (C.char 'u' <* C.char '{')
      digits <- M.takeWhileP (Just "hexadecimal digit") isHexDigit
      when (T.null digits) M.empty
      _ <- C.char '}'
      when (unicodeCodepoint digits == Nothing) M.empty
      pure ("u{" <> digits <> "}")

    octalBody = do
      first <- M.satisfy (\c -> c >= '0' && c <= '7')
      second <- optional (M.satisfy (\c -> c >= '0' && c <= '7'))
      third <- optional (M.satisfy (\c -> c >= '0' && c <= '7'))
      pure (T.pack (first : [c | Just c <- [second, third]]))

    hexBody = do
      _ <- C.char 'x'
      first <- M.satisfy isHexDigit
      second <- optional (M.satisfy isHexDigit)
      pure (T.cons 'x' (T.pack (first : [c | Just c <- [second]])))

unicodeCodepoint :: Text -> Maybe Int
unicodeCodepoint digits
  | T.null digits || T.length digits > 6 || not (T.all isHexDigit digits) = Nothing
  | value > 0x10FFFF = Nothing
  | otherwise = Just value
  where
    value = T.foldl' (\acc digit -> acc * 16 + digitToInt digit) 0 digits

-- | Merge neighbouring literal chunks left over from backtracking or line
-- joining into single parts, keeping the AST canonical.
mergeLiterals :: [StringPart a] -> [StringPart a]
mergeLiterals = \case
  [] -> []
  StrLit t : rest -> collect [t] rest
  p : rest -> p : mergeLiterals rest
  where
    collect chunks (StrLit t : rest) = collect (t : chunks) rest
    collect chunks rest = StrLit (T.concat (reverse chunks)) : mergeLiterals rest

data HeredocHeader = HeredocHeader !Text | NowdocHeader !Text

data ClosingIndent = NoClosingIndent | SpaceIndent !Int | TabIndent !Int

closingIndentText :: ClosingIndent -> Text
closingIndentText = \case
  NoClosingIndent -> T.empty
  SpaceIndent width -> T.replicate width " "
  TabIndent width -> T.replicate width "\t"

-- | Heredoc and Nowdoc (including flexible indented syntax).
--
-- A heredoc body interpolates like a double-quoted string, so one that embeds
-- expressions parses to 'LitHeredocInterpolated' parts (Issue #234); one that
-- does not stays a 'LitHeredoc'. A nowdoc body is always literal.
--
-- Only the header (up to and including the opening newline) is guarded by
-- @M.try@; the body is not. A body failure (an unterminated heredoc, Issue
-- #84) must propagate without rolling back, so megaparsec reports it as the
-- furthest error instead of the offset-0 failure of the surrounding
-- alternatives.
literalHeredocOrNowdoc :: Parser (Expr Span) -> Parser (Literal Span)
literalHeredocOrNowdoc parseInterpExpr = M.label "heredoc or nowdoc" $ lexeme $ withSpan $ do
  header <- M.try $ do
    -- An optional binary prefix @b@ / @B@ (Issue #186) immediately precedes
    -- the @<<<@ delimiter, mirroring PHP's lexer. Like string literals
    -- (Issue #143), it must abut @<<<@; @M.try@ keeps an identifier starting
    -- with @b@ / @B@ available to surrounding expression alternatives.
    _ <- optional (C.char 'b' <|> C.char 'B') *> C.string "<<<"
    _ <- many (C.char ' ' <|> C.char '\t')
    t <- parseTag
    _ <- C.char '\n' <|> (C.char '\r' *> optional (C.char '\n') *> pure '\n')
    pure t

  let tag = case header of
        HeredocHeader name -> name
        NowdocHeader name -> name
  -- A mixed closer fails at the first body line, before body consumption.
  indent <- classifyIndent =<< lookAhead (closingIndent tag)
  case header of
    NowdocHeader _ -> do
      content <- T.intercalate "\n" <$> bodyLines tag indent (\lead -> (lead <>) <$> M.takeWhileP Nothing (/= '\n'))
      pure (\sp -> LitHeredoc sp tag content True content)
    HeredocHeader _ -> do
      bodyParts <- bodyLines tag indent $ \lead -> do
        (raw, parts) <- M.match (interpolatedParts parseInterpExpr HeredocLine)
        pure (lead <> raw, [StrLit lead | not (T.null lead)] ++ parts)
      let raw = T.intercalate "\n" (map fst bodyParts)
          parts = mergeLiterals (intercalate [StrLit "\n"] (map snd bodyParts))
      pure $ \sp -> case [e | StrExpr e <- parts] of
        [] -> LitHeredoc sp tag (T.concat [t | StrLit t <- parts]) False raw
        _  -> LitHeredocInterpolated sp tag parts
  where
    parseTag =
      (do
        _ <- C.char '\''
        t <- rawIdentifier
        _ <- C.char '\''
        pure (NowdocHeader t))
      <|> (do
        _ <- C.char '"'
        t <- rawIdentifier
        _ <- C.char '"'
        pure (HeredocHeader t))
      <|> (do
        t <- rawIdentifier
        pure (HeredocHeader t))

    lineIndent = T.pack <$> many (C.char ' ' <|> C.char '\t')

    atClosingLabel tag =
      (True <$ lookAhead (M.try (C.string tag *> M.notFollowedBy (M.satisfy isIdentChar)))) <|> pure False

    isIdentChar c = isAlphaNum c || c == '_' || c >= '\x80'

    -- At end of input without a closing label, nothing can be consumed and
    -- the recursion would never advance: fail with a parse error instead of
    -- looping (Issue #84).
    failAtEof tag = do
      atEof <- M.atEnd
      when atEof
        (M.label ("heredoc end (" <> T.unpack tag <> ")") M.empty)

    closingIndent tag = do
      ind <- lineIndent
      isEnd <- atClosingLabel tag
      if isEnd
        then pure ind
        else do
          failAtEof tag
          _ <- M.takeWhileP Nothing (/= '\n')
          _ <- optional (C.char '\n')
          closingIndent tag

    -- The body lines up to and including the closing label. Each line's
    -- leading whitespace, less the closing indentation, is handed to @line@.
    bodyLines :: Text -> ClosingIndent -> (Text -> Parser l) -> Parser [l]
    bodyLines tag ind line = do
      lineStart <- M.getOffset
      lead <- lineIndent
      isEnd <- atClosingLabel tag
      if isEnd
        then [] <$ C.string tag
        else do
          failAtEof tag
          l <- line =<< stripIndent lineStart ind lead
          _ <- optional (C.char '\n')
          (l :) <$> bodyLines tag ind line

    classifyIndent :: Text -> Parser ClosingIndent
    classifyIndent raw
      | T.null raw = pure NoClosingIndent
      | T.all (== ' ') raw = pure (SpaceIndent (T.length raw))
      | T.all (== '\t') raw = pure (TabIndent (T.length raw))
      | otherwise = mixedIndentation

    -- PHP's wording for indentation that disagrees with the closer's. The
    -- offset must already be at the line PHP would name.
    mixedIndentation :: Parser a
    mixedIndentation =
      M.fancyFailure . S.singleton . M.ErrorFail $
        "Invalid indentation - tabs and spaces cannot be mixed"

    -- The closing label's indentation is removed from every body line, so no
    -- body line may be indented less than the closer; PHP rejects one that is
    -- (Issue #240). It counts characters rather than columns, and exempts a
    -- line that is whitespace to its end. Wherever the two indentations do
    -- overlap they must agree character for character (Issue #262), which an
    -- exempt line is held to as well: PHP rejects a tab under a space-indented
    -- closer even on a line that is otherwise blank.
    stripIndent :: Int -> ClosingIndent -> Text -> Parser Text
    stripIndent lineStart indent lead = do
      let ind = closingIndentText indent
          shared = min (T.length ind) (T.length lead)
      when (T.take shared lead /= T.take shared ind) $
        M.setOffset lineStart *> mixedIndentation
      blank <- M.option False (True <$ lookAhead (C.char '\n'))
      if blank || T.length lead >= T.length ind
        then pure (T.drop (T.length ind) lead)
        else do
          M.setOffset lineStart
          M.fancyFailure . S.singleton . M.ErrorFail $
            "Invalid body indentation level (expecting an indentation level of at least "
              <> show (T.length ind) <> ")"
