{-# LANGUAGE OverloadedStrings #-}

module Test.ExpressionSpec (expressionTests) where

import Test.Tasty
import Test.Tasty.HUnit
import Control.Exception (evaluate)
import Control.Monad (forM_, unless, when)
import Data.Text (Text)
import qualified Data.Text as T
import System.Timeout (timeout)
import Language.PHP
import qualified Language.PHP.Parser.Lexer as Lexer
import qualified Language.PHP.Parser.Expression as ExprParser
import Language.PHP.Parser.Expression (Grammar (..))
import qualified Language.PHP.Parser.Statement as Statement

expressionTests :: TestTree
expressionTests = testGroup "Expression Specifications"
  [ testCase "Heredoc and string literal runs keep their content (Issue #411)" $ do
      let linesOfText = T.intercalate "\n" (replicate 1000 "line")
          heredoc = "<<<END\n" <> linesOfText <> "\nEND"
          nowdoc = "<<<'END'\n" <> linesOfText <> "\nEND"
      forM_ [(False, heredoc), (True, nowdoc)] $ \(isNowdoc, src) ->
        case parseExpression "issue411.php" src of
          Right expr@(ExprLit _ (LitHeredoc _ "END" value actualNowdoc raw)) -> do
            assertEqual "decoded content" linesOfText value
            assertEqual "raw content" linesOfText raw
            assertEqual "nowdoc flag" isNowdoc actualNowdoc
            assertRoundTripExpr expr
          result -> assertFailure (show result)
      case parseExpression "issue411.php" "<<<END\nleft{\\n\nmore $x after{\\t\nend\nEND" of
        Right expr@(ExprLit _ (LitHeredocInterpolated _ "END"
          [StrLit "left{\n\nmore ", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "x"))), StrLit " after{\t\nend"])) ->
            assertRoundTripExpr expr
        result -> assertFailure (show result)
      case parseExpression "issue411.php" "\"a{{b $x c{{d\"" of
        Right expr@(ExprLit _ (LitInterpolated _
          [StrLit "a{{b ", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "x"))), StrLit " c{{d"])) ->
            assertRoundTripExpr expr
        result -> assertFailure (show result)
      case parseExpression "issue411.php" "\"{{{{\"" of
        Right (ExprLit _ (LitString _ "{{{{" "\"{{{{\"")) -> pure ()
        result -> assertFailure (show result)

  , testCase "Low-precedence keyword operands parse (Issue #389)" $ do
      forM_
        [ "<?php $x = (string) include \"f.php\";"
        , "<?php if (false === include \"f.php\") {}"
        , "<?php $x = $a ?? include \"f.php\";"
        , "<?php $x = 1 + require \"f.php\";"
        , "<?php $x = (int) require_once \"f.php\";"
        , "<?php $x = !print 1;"
        , "<?php $x = (string) print 1;"
        , "<?php $x = $a && print 1;"
        , "<?php function g() { $x = 1 + yield 1; }"
        , "<?php function g() { $x = (int) yield 1; }"
        , "<?php function g() { $x = $a ?? yield 1; }"
        ] $ \src -> case parseProgram "issue389.php" src of
          Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
          Right ast -> case parseProgram "issue389.php" (prettyPrint ast) of
            Left err -> assertFailure (show (formatParseError err))
            Right reparsed -> assertEqual (T.unpack src ++ ": round trip")
              (stripAnnotations ast) (stripAnnotations reparsed)

  , testCase "Keyword operand grouping (Issue #389)" $ do
      let keywords = ["include", "include_once", "require", "require_once", "print",
                      "yield", "yield from"]
          operands = [k <> " $a = $b + $c ?? $d ? $e : $f" | k <- keywords]
                     ++ ["yield", "yield $a => $b + $c"]
          contexts = [("$x " <> op <> " ", "")
                     | op <- ["||", "&&", "|", "^", "&", "==", "!=", "===", "!==", "<>",
                              "<", "<=", ">", ">=", "<=>", ".", "<<", ">>", "+", "-",
                              "*", "/", "%", "**", "??", "and", "or", "xor"]]
                     ++ [(op, "") | op <- ["!", "~", "+", "-", "@", "(int)", "(float)",
                                             "(string)", "(bool)", "(array)", "(object)", "clone "]]
      forM_ operands $ \operand -> forM_ contexts $ \(prefix, suffix) -> do
        let src = prefix <> operand <> suffix
            expected = prefix <> "(" <> operand <> ")" <> suffix
        case (parseExpression "issue389.php" src, parseExpression "issue389.php" expected) of
          (Right expr, Right grouped) -> do
            assertEqual (T.unpack src ++ ": grouping")
              (stripAnnotations grouped) (stripAnnotations expr)
            assertRoundTripExpr expr
          results -> assertFailure (T.unpack src ++ ": " ++ show results)

  , testCase "Restricted operands reject bare keywords (Issue #389)" $ do
      forM_ ["include $f", "require $f", "print 1", "yield 1", "yield from $f"] $ \operand ->
        forM_ ["++", "--", "$a instanceof "] $ \prefix ->
          case parseExpression "issue389.php" (prefix <> operand) of
            Left _ -> pure ()
            Right expr -> assertFailure (T.unpack (prefix <> operand) ++ ": accepted " ++ show expr)

  , testCase "Suppressed includes parse and round-trip (Issue #372)" $ do
      forM_ ["include", "include_once", "require", "require_once"] $ \keyword ->
        forM_ ["$f", "\"x\"", "$a . '.php'"] $ \operand -> do
          let src = "<?php @" <> keyword <> " " <> operand <> ";"
          case parseProgram "issue372.php" src of
            Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
            Right ast -> case parseProgram "issue372.php" (prettyPrint ast) of
              Left err -> assertFailure (show (formatParseError err))
              Right reparsed -> assertEqual (T.unpack src)
                (stripAnnotations ast) (stripAnnotations reparsed)

  , testCase "Suppressed include precedence (Issue #372)" $ do
      forM_ [("include", IncInclude), ("include_once", IncIncludeOnce),
             ("require", IncRequire), ("require_once", IncRequireOnce)] $ \(keyword, inc) -> do
        case parseExpression "issue372.php" ("@" <> keyword <> " $a . '.php'") of
          Right expr@(ExprUnary _ OpErrorSuppress (ExprInclude _ actualInc
            (ExprBinary _ OpConcat (ExprVar _ (SimpleVar _ (VarName _ "a")))
              (ExprLit _ (LitString _ ".php" _))))) -> do
                assertEqual "include kind" inc actualInc
                assertRoundTripExpr expr
          result -> assertFailure ("Expected suppression of include with concat operand: " ++ show result)
        case parseExpression "issue372.php" ("$x = @" <> keyword <> " \"x\"") of
          Right expr@(ExprAssign _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "x")))
            (ExprUnary _ OpErrorSuppress (ExprInclude _ actualInc _))) -> do
              assertEqual "assigned include kind" inc actualInc
              assertRoundTripExpr expr
          result -> assertFailure ("Expected assignment of suppressed include: " ++ show result)

  , testCase "Other prefix operators accept include (Issue #372)" $ do
      forM_ ["!", "~", "+", "-", "@@", "!@"] $ \op ->
        case parseExpression "issue372.php" (op <> "include $a . '.php'") of
          Left err -> assertFailure (show (formatParseError err))
          Right expr -> assertRoundTripExpr expr

  , testCase "Restricted operands reject bare include (Issue #372)" $ do
      forM_ ["++include $f", "--include $f", "$a instanceof include $f"] $ \src ->
        case parseExpression "issue372.php" src of
          Left _ -> pure ()
          Right expr -> assertFailure (T.unpack src ++ ": accepted " ++ show expr)

  , testCase "Throw operands parse and round-trip (Issue #370)" $ do
      forM_
        [ "<?php $a || throw new E();"
        , "<?php $a && throw new E();"
        , "<?php $x = 1 + throw new E();"
        , "<?php $x = !throw new E();"
        ] $ \src -> case parseProgram "issue370.php" src of
          Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
          Right ast -> case parseProgram "issue370.php" (prettyPrint ast) of
            Left err -> assertFailure (show (formatParseError err))
            Right reparsed -> assertEqual (T.unpack src)
              (stripAnnotations ast) (stripAnnotations reparsed)

  , testCase "Throw operand precedence (Issue #370)" $ do
      let cases =
            [ ("$a || throw $e && $f", \case
                ExprBinary _ OpBoolOr (ExprVar _ (SimpleVar _ (VarName _ "a")))
                  (ExprThrow _ (ExprBinary _ OpBoolAnd
                    (ExprVar _ (SimpleVar _ (VarName _ "e")))
                    (ExprVar _ (SimpleVar _ (VarName _ "f"))))) -> True
                _ -> False)
            , ("throw $e || $a", \case
                ExprThrow _ (ExprBinary _ OpBoolOr
                  (ExprVar _ (SimpleVar _ (VarName _ "e")))
                  (ExprVar _ (SimpleVar _ (VarName _ "a")))) -> True
                _ -> False)
            , ("!throw $e = $f", \case
                ExprUnary _ OpBoolNot (ExprThrow _ (ExprAssign _ Nothing _ _)) -> True
                _ -> False)
            ]
      forM_ cases $ \(src, matches) ->
        case parseExpression "issue370.php" src of
          Left err -> assertFailure (show (formatParseError err))
          Right expr -> do
            assertBool (T.unpack src ++ ": AST shape") (matches expr)
            assertRoundTripExpr expr

  , testCase "Throw in binary and prefix operands (Issue #370)" $ do
      let cases =
            [ "$a " <> op <> " throw $e + $f"
            | op <- ["||", "&&", "|", "^", "&", "==", "!=", "===", "!==", "<>",
                     "<", "<=", ">", ">=", "<=>", ".", "<<", ">>", "+", "-",
                     "*", "/", "%", "**", "??", "and", "or", "xor"]
            ] ++
            [ op <> "throw $e + $f"
            | op <- ["!", "~", "+", "-", "@", "(int)", "(float)", "(string)",
                     "(bool)", "(array)", "(object)", "clone "]
            ] ++
            [ "$a ?? throw $e ? $b : $c", "$a ? $b : $c || throw $e ? $f : $g" ]
      forM_ cases $ \src -> case parseExpression "issue370.php" src of
        Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
        Right expr -> assertRoundTripExpr expr

  , testCase "Restricted operands still reject bare throw (Issue #370)" $ do
      forM_ ["$a instanceof throw $e", "++throw $e", "--throw $e"] $ \src ->
        case parseExpression "issue370.php" src of
          Left _ -> pure ()
          Right expr -> assertFailure (T.unpack src ++ ": accepted " ++ show expr)

  , testCase "instanceof rejects calls, constants and literals (Issue #393)" $ do
      forM_ [ "$x instanceof f()", "$x instanceof $a->b()", "$x instanceof A::class"
            , "$x instanceof A::B", "$x instanceof A::m()", "$x instanceof \"A\""
            , "$x instanceof $a::B", "$x instanceof $a[0]()", "$x instanceof ($a)->b"
            , "$x instanceof $a++", "$x instanceof 1"
            ] $ \src -> case parseProgram "issue393.php" ("<?php " <> src <> ";") of
              Left _ -> pure ()
              Right ast -> assertFailure (T.unpack src ++ ": accepted " ++ show ast)

  , testCase "instanceof accepts class name references (Issue #393)" $ do
      let cases =
            [ ("$x instanceof A", "$x instanceof (A)")
            , ("$x instanceof static", "$x instanceof static")
            , ("$x instanceof \\A\\B", "$x instanceof (\\A\\B)")
            , ("$x instanceof $a", "$x instanceof ($a)")
            , ("$x instanceof $$a", "$x instanceof ($$a)")
            , ("$x instanceof $a->b", "$x instanceof ($a->b)")
            , ("$x instanceof $a?->b", "$x instanceof ($a?->b)")
            , ("$x instanceof $a->$b", "$x instanceof ($a->$b)")
            , ("$x instanceof $a[0]", "$x instanceof ($a[0])")
            , ("$x instanceof $a::$b", "$x instanceof ($a::$b)")
            , ("$x instanceof A::$b[0]->c", "$x instanceof (A::$b[0]->c)")
            , ("$x instanceof $a->b::$c", "$x instanceof ($a->b::$c)")
            , ("$x instanceof ($a->b())", "$x instanceof ($a->b())")
            , ("$x instanceof (f())", "$x instanceof (f())")
            , ("$x instanceof (A::class)", "$x instanceof (A::class)")
            , ("$x instanceof (A::B)", "$x instanceof (A::B)")
            , ("$x instanceof (A::m())", "$x instanceof (A::m())")
            , ("$x instanceof (\"A\")", "$x instanceof (\"A\")")
            , ("$x instanceof $a . \"B\"", "($x instanceof $a) . \"B\"")
            , ("$x instanceof $a ** 2", "($x instanceof $a) ** 2")
            , ("$x instanceof A ** 2 ** 3", "($x instanceof A) ** (2 ** 3)")
            , ("$x instanceof A ** $b = 1", "($x instanceof A) ** ($b = 1)")
            , ("$x instanceof A instanceof B", "($x instanceof A) instanceof B")
            ]
      forM_ cases $ \(src, expected) -> do
        let program expr = "<?php " <> expr <> ";"
        case (parseProgram "issue393.php" (program src),
              parseProgram "issue393.php" (program expected)) of
          (Right ast, Right expectedAst) -> do
            assertEqual (T.unpack src)
              (stripAnnotations expectedAst) (stripAnnotations ast)
            case parseProgram "issue393.php" (prettyPrint ast) of
              Left err -> assertFailure (show (formatParseError err))
              Right reparsed -> assertEqual (T.unpack src ++ ": round trip")
                (stripAnnotations ast) (stripAnnotations reparsed)
          (actual, expectedResult) -> assertFailure
            (T.unpack src ++ ": " ++ show (actual, expectedResult))

  , testCase "Assignment in tighter-binding operands (Issue #368)" $ do
      let cases =
            [ ("$a && $b = 1", "$a && ($b = 1)")
            , ("$a = $b ?? $c = 1", "$a = ($b ?? ($c = 1))")
            , ("false !== $p = 1", "false !== ($p = 1)")
            , ("$x = ! $v = 1", "$x = !($v = 1)")
            , ("$x = 1 + $y = 2", "$x = 1 + ($y = 2)")
            , ("$x = $a . $b = 2", "$x = $a . ($b = 2)")
            , ("$x = -$a = 1", "$x = -($a = 1)")
            , ("$x = @$a = 1", "$x = @($a = 1)")
            , ("$x = (int) $a = 1", "$x = (int)($a = 1)")
            , ("$a instanceof B && $c = 1", "($a instanceof B) && ($c = 1)")
            , ("$a && $b = 1 || $c", "$a && ($b = (1 || $c))")
            , ("$a && $b += 1", "$a && ($b += 1)")
            , ("$a && $b ??= 1", "$a && ($b ??= 1)")
            , ("$a && $b =& $c", "$a && ($b =& $c)")
            , ("$a ** $b = 1", "$a ** ($b = 1)")
            , ("$a instanceof ($b = $c)", "$a instanceof ($b = $c)")
            , ("$a && $b[0] = 1", "$a && ($b[0] = 1)")
            , ("$a && $b->c = 1", "$a && ($b->c = 1)")
            , ("$a && C::$b = 1", "$a && (C::$b = 1)")
            , ("$a && [$b, $c] = $d", "$a && ([$b, $c] = $d)")
            ] ++
            [ ("$a && $b " <> op <> " 1", "$a && ($b " <> op <> " 1)")
            | op <- ["-=", "*=", "**=", "/=", "%=", ".=", "&=", "|=", "^=", "<<=", ">>="]
            ] ++
            [ (op <> "$a = 1", op <> "($a = 1)")
            | op <- ["+", "~", "(string)", "(bool)", "(array)", "(object)", "(float)"]
            ]
      forM_ cases $ \(src, expected) -> do
        let program expr = "<?php " <> expr <> ";"
        case (parseProgram "issue368.php" (program src),
              parseProgram "issue368.php" (program expected)) of
          (Right ast, Right expectedAst) -> do
            assertEqual (T.unpack src ++ ": operand assignment shape")
              (stripAnnotations expectedAst) (stripAnnotations ast)
            case parseProgram "issue368.php" (prettyPrint ast) of
              Left err -> assertFailure (show (formatParseError err))
              Right reparsed -> assertEqual (T.unpack src ++ ": round trip")
                (stripAnnotations ast) (stripAnnotations reparsed)
          (actual, expectedResult) -> assertFailure
            (T.unpack src ++ ": " ++ show (actual, expectedResult))

  , testCase "Invalid assignment operands stay rejected (Issue #368)" $ do
      forM_ [ "$a . 3.0 = 1", "1 + 2 = 3", "$a && foo() = 1"
            , "!1 = 2", "(int) 1 = 2", "$a && $b?->c = 1"
            , "$a && [$b] += $c", "$a && $b =& 1"
            , "$a + $b =& $c + 1", "$a && $b =& $c ?? $d"
            , "$a instanceof $b = 1"
            ] $ \src -> case parseProgram "issue368.php" ("<?php " <> src <> ";") of
              Left _ -> pure ()
              Right ast -> assertFailure (T.unpack src ++ ": accepted " ++ show ast)

  , testCase "Original assignment operand programs round-trip (Issue #368)" $ do
      forM_
        [ "<?php if ($a && $b = 1) {}"
        , "<?php $a = $b ?? $c = 1;"
        , "<?php if (false !== $p = 1) {}"
        , "<?php $x = ! $v = 1;"
        , "<?php $x = 1 + $y = 2;"
        , "<?php $x = $a . $b = 2;"
        , "<?php $x = -$a = 1;"
        , "<?php $x = @$a = 1;"
        , "<?php $x = (int) $a = 1;"
        , "<?php if ($a instanceof B && $c = 1) {}"
        ] $ \src -> case parseProgram "issue368.php" src of
          Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
          Right ast -> case parseProgram "issue368.php" (prettyPrint ast) of
            Left err -> assertFailure (show (formatParseError err))
            Right reparsed -> assertEqual (T.unpack src)
              (stripAnnotations ast) (stripAnnotations reparsed)

  , testCase "Empty block comment /**/ is skipped before an expression" $ do
      case parseExpression "comment.php" "/**/ 1" of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprLit (Annotated _ triv) (LitInt _ 1 _)) ->
          assertEqual "trivia is empty block comment" [CommentBlock ""] triv
        other -> assertFailure ("Expected integer 1, got: " ++ show other)

  , testCase "Removed casts are rejected and supported casts round-trip (Issue #146)" $ do
      forM_ ["(unset)0", "(real)0"] $ \src ->
        case parseExpression "issue146.php" src of
          Left _ -> pure ()
          Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)

      forM_ [ "(int)0"
            , "(integer)0"
            , "(float)0"
            , "(double)0"
            , "(string)0"
            , "(binary)0"
            , "(bool)0"
            , "(boolean)0"
            , "(array)0"
            , "(object)0"
            ] $ \src ->
        case parseExpression "issue146.php" src of
          Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
          Right expr -> assertRoundTripExpr expr

  , testCase "instanceof precedence and round trips (Issue #141)" $ do
      let cases =
            [ ("addition", "$x instanceof Foo + 1", \case
                ExprBinary _ OpAdd (ExprBinary _ OpInstanceof _ _) _ -> True
                _ -> False)
            , ("multiplication", "$x instanceof Foo * 2", \case
                ExprBinary _ OpMul (ExprBinary _ OpInstanceof _ _) _ -> True
                _ -> False)
            , ("concatenation", "$x instanceof Foo . 'bar'", \case
                ExprBinary _ OpConcat (ExprBinary _ OpInstanceof _ _) _ -> True
                _ -> False)
            , ("shift", "$x instanceof Foo << 1", \case
                ExprBinary _ OpShiftLeft (ExprBinary _ OpInstanceof _ _) _ -> True
                _ -> False)
            , ("pipe", "$x instanceof Foo |> trim", \case
                ExprBinary _ OpPipe (ExprBinary _ OpInstanceof _ _) _ -> True
                _ -> False)
            , ("equality", "$x instanceof Foo == true", \case
                ExprBinary _ OpEq (ExprBinary _ OpInstanceof _ _) _ -> True
                _ -> False)
            ]
      forM_ cases $ \(name, src, matches) ->
        case parseExpression "instanceof.php" src of
          Left err -> assertFailure (name ++ ": " ++ show (formatParseError err))
          Right expr -> do
            assertBool (name ++ ": instanceof precedence") (matches expr)
            let printed = prettyPrintExpr expr
            case parseExpression "instanceof.php" printed of
              Left err -> assertFailure (name ++ ": pretty output does not parse: "
                                         ++ T.unpack printed ++ "\n"
                                         ++ show (formatParseError err))
              Right reparsed ->
                assertEqual (name ++ ": pretty-print round trip")
                  (stripAnnotations expr)
                  (stripAnnotations reparsed)

  , testCase "Concatenation binds looser than additive and shift operators (Issue #232)" $ do
      let cases =
            [ ("addition", "\"a\" . 1 + 2", \case
                ExprBinary _ OpConcat _ (ExprBinary _ OpAdd _ _) -> True
                _ -> False)
            , ("subtraction", "\"a\" . 5 - 2", \case
                ExprBinary _ OpConcat _ (ExprBinary _ OpSub _ _) -> True
                _ -> False)
            , ("shift left", "1 . 2 << 3", \case
                ExprBinary _ OpConcat _ (ExprBinary _ OpShiftLeft _ _) -> True
                _ -> False)
            , ("shift right", "8 . 4 >> 1", \case
                ExprBinary _ OpConcat _ (ExprBinary _ OpShiftRight _ _) -> True
                _ -> False)
            ]
      forM_ cases $ \(name, src, matches) ->
        case parseExpression "issue232.php" src of
          Left err -> assertFailure (name ++ ": " ++ show (formatParseError err))
          Right expr -> do
            assertBool (name ++ ": concat precedence") (matches expr)
            let printed = prettyPrintExpr expr
            case parseExpression "issue232.php" printed of
              Left err -> assertFailure (name ++ ": pretty output does not parse: "
                                         ++ T.unpack printed ++ "\n"
                                         ++ show (formatParseError err))
              Right reparsed ->
                assertEqual (name ++ ": pretty-print round trip")
                  (stripAnnotations expr)
                  (stripAnnotations reparsed)

  , testCase "Node spans exclude trailing trivia (Issue #365)" $ do
      case parseExpression "e.php" "$a  +  $b" of
        Right (ExprBinary _ _ left _) -> do
          let sp = annValue (getAnnotation left)
          assertEqual "variable offsets" (0, 2)
            (posOffset (spanStart sp), posOffset (spanEnd sp))
        other -> assertFailure (show other)
      let src = "<?php\nfoo();\n/** Adds one. */\nfunction g(int   $a) {}\n"
          slice ann = let sp = annValue ann
                      in T.take (posOffset (spanEnd sp) - posOffset (spanStart sp))
                           (T.drop (posOffset (spanStart sp)) src)
      case parseProgram "spans.php" src of
        Right (Program _ [StmtExpr stmtAnn _, StmtFunction funAnn fun]) -> do
          assertEqual "statement" "foo();" (slice stmtAnn)
          assertEqual "function" "function g(int   $a) {}" (slice funAnn)
          assertEqual "docblock remains attached" [DocBlock " Adds one. "] (annTrivia funAnn)
          case funcParams fun of
            [param] -> case paramType param of
              Just (SimpleType ann _) -> assertEqual "parameter type" "int" (slice ann)
              other -> assertFailure (show other)
            other -> assertFailure (show other)
        other -> assertFailure (show other)
      let multi = "<?php\nfunction f(int $a): int {\n  return $a;\n}\n\nclass C {}"
      case parseProgram "multi.php" multi of
        Right (Program _ [StmtFunction ann _, StmtClass _ _]) -> do
          let sp = annValue ann
          assertEqual "multiline function ends at brace"
            "function f(int $a): int {\n  return $a;\n}"
            (T.take (posOffset (spanEnd sp) - posOffset (spanStart sp))
              (T.drop (posOffset (spanStart sp)) multi))
        other -> assertFailure (show other)

  , testCase "Raw tokens retain their full spans (Issue #365)" $ do
      forM_ ["$a", "foo", "123", "'a '", "\"$a x\""] $ \src ->
        case parseExpression "raw.php" src of
          Right expr -> do
            let sp = annValue (getAnnotation expr)
            assertEqual (T.unpack src) (0, T.length src)
              (posOffset (spanStart sp), posOffset (spanEnd sp))
          other -> assertFailure (show other)

  , testCase "Span boundaries handle raw tokens and repeated trivia consumers (Issue #365)" $ do
      let cases =
            [ ("raw token after symbol", "(foo)", (1, 4),
                Lexer.symbol "(" *> Lexer.spanned Lexer.rawIdentifier <* Lexer.symbol ")")
            , ("repeated sc", "foo /* comment */  ", (0, 3),
                Lexer.spanned (Lexer.symbol "foo" <* Lexer.sc))
            , ("scNoNewline", "foo /* comment */  \n", (0, 3),
                Lexer.spanned (Lexer.rawIdentifier <* Lexer.scNoNewline) <* Lexer.sc)
            ]
      forM_ cases $ \(name, src, expected, parser) ->
        case Lexer.runPHPParser parser "lexer.php" src of
          Right ((sp, _), _) -> assertEqual name expected
            (posOffset (spanStart sp), posOffset (spanEnd sp))
          Left err -> assertFailure (show err)

  , testCase "Successful AST spans report input offsets (Issue #47)" $ do
      case parseExpression "offsets.php" "  $a + $b" of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprBinary _ _ left right) -> do
          let startA = spanStart (annValue (getAnnotation left))
              startB = spanStart (annValue (getAnnotation right))
          assertEqual "first variable column" 3 (posColumn startA)
          assertEqual "second variable column" 8 (posColumn startB)
          assertEqual "first variable offset" 2 (posOffset startA)
          assertEqual "second variable offset" 7 (posOffset startB)
        other -> assertFailure ("Expected $a + $b, got: " ++ show other)

  , testCase "Unary minus binds looser than exponentiation (Issue #45)" $ do
      let cases =
            [ ("-2 ** 2", "-(2 ** 2)")
            , ("+2 ** 2", "+(2 ** 2)")
            , ("~2 ** 2", "~(2 ** 2)")
            , ("-2 ** 3 ** 2", "-(2 ** (3 ** 2))")
            ] :: [(Text, String)]
      forM_ cases $ \(src, expected) ->
        case parseExpression "pow.php" src of
          Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
          Right (ExprUnary _ _ (ExprBinary _ OpPow _ _)) -> pure ()
          Right other -> assertFailure (show src ++ ": expected " ++ expected
                                        ++ ", got: " ++ show other)

  , testCase "Parenthesized negative base stays the base of ** (Issue #45)" $ do
      case parseExpression "pow.php" "(-2) ** 2" of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprBinary _ OpPow (ExprUnary _ OpUnaryMinus _) _) -> pure ()
        other -> assertFailure ("Expected (-2) ** 2 exponentiation, got: " ++ show other)

  , testCase "Increment and decrement keep PHP's greedy tokenization (Issue #282)" $ do
      forM_ ["--1", "++1", "---1", "+++1"] $ \src ->
        case parseExpression "issue282.php" src of
          Left _ -> pure ()
          Right expr -> assertFailure ("Expected parse failure for " ++ show src
                                      ++ ", got: " ++ show expr)

      forM_ ["- -1", "+ +1", "++$x", "--$x", "$x++", "$x--"
            , "++$obj->prop", "--$arr[0]", "++Foo::$bar"] $ \src ->
        assertParsesOkExpr src

  , testCase "Anonymous class expression attributes parse into the AST (Issue #46)" $ do
      case parseExpression "anon.php" "new #[Attribute] class {}" of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprNewAnonClass _ [AttributeGroup _ [Attribute _ (QualifiedName _ NameUnqualified ["Attribute"]) []]] _ _ _ _ _) -> pure ()
        other -> assertFailure ("Expected an attributed anonymous class expression, got: " ++ show other)
      case parseExpression "anon.php" "new #[Attribute] NamedClass()" of
        Left _ -> pure ()
        Right other -> assertFailure ("Expected attributes on named instantiation to be rejected, got: " ++ show other)

  , testCase "Match expression with multiple patterns and default" $ do
      let src = "match ($status) { 200, 201 => 'success', 400 => 'bad request', default => 'unknown' }"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprMatch _ _ arms -> do
            assertEqual "match arm count" 3 (length arms)
            case arms of
              [MatchArm _ [_, _] _, MatchArm _ [_] _, MatchDefault _ _] -> pure ()
              _ -> assertFailure "Unexpected arm structure"
          other -> assertFailure ("Expected ExprMatch, got: " ++ show other)

  , testCase "Match arm condition list with trailing comma (Issue #115)" $ do
      let src = "match ($x) { 1, 2, => 'val' }"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprMatch _ _ [MatchArm _ conds _] ->
            assertEqual "condition count" 2 (length conds)
          other -> assertFailure ("Expected two-condition match arm, got: " ++ show other)
      forM_ [ "match ($x) { 1, 2 => 'val' }"
            , "match ($x) { 1 => 'val' }"
            , "match ($x) { default => 'd' }"
            , "match ($x) { 1, 2, => 'val', 3, => 'three', default => 'd' }"
            ] $ \okSrc ->
        case parseExpression "test.php" okSrc of
          Left err -> assertFailure (show okSrc ++ ": " ++ show (formatParseError err))
          Right _ -> pure ()

  , testCase "Reject a dot followed by a digit as concatenation (Issue #347)" $ do
      forM_
        [ "<?php $a = \"hello\" .1;"
        , "<?php $b = $x .123;"
        , "<?php $c = 10.0.0;"
        , "<?php $d = 10..20;"
        ]
        assertRejectsProgram
      forM_
        [ "<?php $a = \"hello\" . 1;"
        , "<?php $b = $x . .5;"
        , "<?php $c = $x.$y;"
        , "<?php $d = 10 . 20;"
        ]
        $ \src -> case parseProgram "test.php" src of
          Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
          Right _ -> pure ()

  , testCase "Reject postfix operations on unparenthesized match expressions (Issue #346)" $ do
      forM_
        [ "<?php $a = match ($x) { 1 => new C() }->method();"
        , "<?php $a = match ($x) { 1 => $o }->prop;"
        , "<?php $a = match ($x) { 1 => $o }?->prop;"
        , "<?php $a = match ($x) { 1 => $fn }();"
        , "<?php $a = match ($x) { 1 => $fn }(...);"
        , "<?php $a = match ($x) { 1 => [1, 2] }[0];"
        , "<?php $a = match ($x) { 1 => 'C' }::X;"
        , "<?php match ($x) { 1 => $y }++;"
        ]
        assertRejectsProgram
      forM_
        [ "<?php $a = (match ($x) { 1 => new C() })->method();"
        , "<?php $a = (match ($x) { 1 => $fn })();"
        , "<?php $a = (match ($x) { 1 => [1, 2] })[0];"
        , "<?php $a = match ($x) { 1 => 2 } + 1;"
        , "<?php $a = match ($x) { 1 => $o->m() };"
        ]
        $ \src -> case parseProgram "test.php" src of
          Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
          Right _ -> pure ()
      forM_
        [ "(match ($x) { 1 => new C() })->method()"
        , "(match ($x) { 1 => $o })?->prop"
        , "(match ($x) { 1 => $fn })()"
        , "(match ($x) { 1 => [1, 2] })[0]"
        ]
        $ \src -> case parseExpression "test.php" src of
          Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
          Right expr -> assertRoundTripExpr expr

  , testCase "Reject match expressions with more than one default arm (Issue #196)" $ do
      let failCases =
            [ "match ($x) { default => 1, default => 2 }"
            , "match ($x) { 1 => 'a', default => 'b', default => 'c' }"
            , "match ($x) { default => 'a', 1 => 'b', default => 'c' }"
            , "match ($x) { default => 1, default => 2, }"
            ]
      forM_ failCases $ \src ->
        case parseExpression "test.php" src of
          Left _ -> pure ()
          Right _ -> assertFailure ("Expected parse failure for: " ++ show src)
      case parseExpression "test.php" "match ($x) { default => 1, default => 2 }" of
        Left err -> assertBool
          "error should reject multiple default arms"
          (maybe False (T.isInfixOf "Match expressions may only contain one default arm") (errorCustom err))
        Right _ -> assertFailure "Expected parse failure but parse succeeded"
      case parseProgram "test.php" "<?php $a = match ($x) { default => 1, default => 2 };" of
        Left err -> assertBool
          "error should reject multiple default arms in parseProgram"
          (maybe False (T.isInfixOf "Match expressions may only contain one default arm") (errorCustom err))
        Right _ -> assertFailure "Expected parse failure for program with duplicate default arms"
      forM_
        [ "match ($x) { default => 1 }"
        , "match ($x) { 1 => 'a', default => 'b' }"
        , "match ($x) { default => 'b', 1 => 'a' }"
        , "match ($x) { 1 => 'a', 2 => 'b' }"
        ] assertParsesOkExpr
      case parseProgram "test.php" "<?php $a = match ($x) { 1 => 'a', default => 'b' };" of
        Left err -> assertFailure (show (formatParseError err))
        Right _ -> pure ()

  , testCase "Reject duplicate parameter names in closure and arrow functions (Issue #198)" $ do
      let failCases =
            [ "function ($x, $x) {}"
            , "function ($x, $y, $x) {}"
            , "static function ($x, $x) {}"
            , "fn($x, $x) => 1"
            , "fn($x, $y, $x) => 1"
            , "static fn($x, $x) => 1"
            , "fn($a, ...$a) => $a"
            ]
      forM_ failCases $ \src ->
        case parseExpression "test.php" src of
          Left _ -> pure ()
          Right _ -> assertFailure ("Expected parse failure for: " ++ show src)
      case parseExpression "test.php" "function ($x, $x) {}" of
        Left err -> assertBool
          "error should reject duplicate parameter names in closure"
          (maybe False (T.isInfixOf "Redefinition of parameter $x") (errorCustom err))
        Right _ -> assertFailure "Expected parse failure but parse succeeded"
      case parseExpression "test.php" "fn($x, $x) => 1" of
        Left err -> assertBool
          "error should reject duplicate parameter names in arrow function"
          (maybe False (T.isInfixOf "Redefinition of parameter $x") (errorCustom err))
        Right _ -> assertFailure "Expected parse failure but parse succeeded"
      forM_
        [ "function ($x, $y) {}"
        , "function ($x, $X) {}"
        , "static function ($x, $y) {}"
        , "fn($x, $y) => 1"
        , "fn($x, $X) => 1"
        , "static fn($x, $y) => 1"
        ] assertParsesOkExpr

  , testCase "First-class callable syntax: strlen(...) and $obj->method(...)" $ do
      let src1 = "strlen(...)"
          src2 = "$this->process(...)"
          src3 = "Config::load(...)"
      case parseExpression "test.php" src1 of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprCall _ _ FirstClassCallable) -> pure ()
        other -> assertFailure ("Expected FirstClassCallable, got: " ++ show other)

      case parseExpression "test.php" src2 of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprMethodCall _ _ _ FirstClassCallable) -> pure ()
        other -> assertFailure ("Expected method FirstClassCallable, got: " ++ show other)

      case parseExpression "test.php" src3 of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprStaticCall _ _ _ FirstClassCallable) -> pure ()
        other -> assertFailure ("Expected static FirstClassCallable, got: " ++ show other)

  , testCase "Leading argument unpacking in calls (Issue #137)" $ do
      let src1 = "foo(...$args)"
          src2 = "$obj->m(...$args)"
          src3 = "Foo::m(...$args)"
          src4 = "foo(...$args, name: 1)"
      case parseExpression "test.php" src1 of
        Left err -> assertFailure ("src1 failed: " ++ show (formatParseError err))
        Right (ExprCall _ _ (ArgsList [Arg _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "args"))) True])) -> pure ()
        other -> assertFailure ("Expected unpacked call arg, got: " ++ show other)

      case parseExpression "test.php" src2 of
        Left err -> assertFailure ("src2 failed: " ++ show (formatParseError err))
        Right (ExprMethodCall _ _ _ (ArgsList [Arg _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "args"))) True])) -> pure ()
        other -> assertFailure ("Expected unpacked method call arg, got: " ++ show other)

      case parseExpression "test.php" src3 of
        Left err -> assertFailure ("src3 failed: " ++ show (formatParseError err))
        Right (ExprStaticCall _ _ _ (ArgsList [Arg _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "args"))) True])) -> pure ()
        other -> assertFailure ("Expected unpacked static call arg, got: " ++ show other)

      case parseExpression "test.php" src4 of
        Left err -> assertFailure ("src4 failed: " ++ show (formatParseError err))
        Right (ExprCall _ _ (ArgsList [Arg _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "args"))) True, Arg _ (Just (Ident _ "name")) (ExprLit _ (LitInt _ 1 _)) False])) -> pure ()
        other -> assertFailure ("Expected mixed args with unpack, got: " ++ show other)

  , testCase "Named arguments in function calls: foo(name: $val, count: 42)" $ do
      let src = "render(template: 'home.php', cache: false, timeout: 30)"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprCall _ _ (ArgsList args)) -> do
          assertEqual "arg count" 3 (length args)
          let names = [n | Arg _ (Just (Ident _ n)) _ _ <- args]
          assertEqual "argument names" ["template", "cache", "timeout"] names
        other -> assertFailure ("Expected call with named args, got: " ++ show other)

  , testCase "Static member access in arguments: func(Foo::CONST), func(Foo::$prop), func(Foo::method())" $ do
      let assertPositional src = case parseExpression "test.php" src of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprCall _ _ (ArgsList [Arg _ mName _ False])) ->
              assertEqual ("no named label expected in " ++ show src) Nothing mName
            other -> assertFailure ("Expected positional call arg, got: " ++ show other)
      assertPositional "func(Foo::CONST)"
      assertPositional "func(Foo::$prop)"
      assertPositional "func(Foo::method())"
      case parseExpression "test.php" "func(Foo::CONST)" of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprCall _ _ (ArgsList [Arg _ _ (ExprClassConstFetch _ _ (ConstNameIdent (Ident _ "CONST"))) False])) -> pure ()
        other -> assertFailure ("Expected class constant fetch arg, got: " ++ show other)

  , testCase "Static variable method calls preserve ExprStaticCall semantics (Issue #127)" $ do
      case parseExpression "test.php" "Foo::$bar()" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprStaticCall _
              (ClassTargetName (QualifiedName _ NameUnqualified ["Foo"]))
              (MemberExpr (ExprVar _ (SimpleVar _ (VarName _ "bar"))))
              (ArgsList []) -> pure ()
            other -> assertFailure ("Expected static variable method call, got: " ++ show other)
          assertEqual "pretty printed" "Foo::$bar()" (prettyPrintExpr expr)
          assertRoundTripExpr expr

  , testCase "Named argument with static member value: func(name: Foo::CONST)" $ do
      let src = "func(name: Foo::CONST)"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprCall _ _ (ArgsList [Arg _ (Just (Ident _ "name")) (ExprClassConstFetch _ _ (ConstNameIdent (Ident _ "CONST"))) False])) -> pure ()
        other -> assertFailure ("Expected named arg with class constant value, got: " ++ show other)

  , testCase "Nullsafe operator chain: $user?->getProfile()?->name" $ do
      let src = "$user?->getProfile()?->name"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprNullsafePropertyFetch _ (ExprNullsafeMethodCall _ _ (MemberIdent (Ident _ "getProfile")) _) (MemberIdent (Ident _ "name")) ->
            pure ()
          other -> assertFailure ("Expected nullsafe chain, got: " ++ show other)

  , testCase "clone postfix on parenthesized operand: clone ($obj)->prop, [0], ->method() (Issue #28)" $ do
      case parseExpression "test.php" "clone ($obj)->prop" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprClone _ (ExprPropertyFetch _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (MemberIdent (Ident _ "prop"))) Nothing ->
            pure ()
          other -> assertFailure ("Expected ExprClone of ExprPropertyFetch, got: " ++ show other)

      case parseExpression "test.php" "clone ($obj)[0]" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprClone _ (ExprArrayAccess _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (Just (ExprLit _ (LitInt _ 0 "0")))) Nothing ->
            pure ()
          other -> assertFailure ("Expected ExprClone of ExprArrayAccess, got: " ++ show other)

      case parseExpression "test.php" "clone ($obj)->method()" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprClone _ (ExprMethodCall _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (MemberIdent (Ident _ "method")) (ArgsList [])) Nothing ->
            pure ()
          other -> assertFailure ("Expected ExprClone of ExprMethodCall, got: " ++ show other)

      case parseExpression "test.php" "clone($obj, ['key' => 'val'])" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprClone _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (Just (ExprArray _ [_])) ->
            pure ()
          other -> assertFailure ("Expected clone-with ExprClone, got: " ++ show other)

  , testCase "Nested parenthesized clone operands parse in linear time (Issue #410)" $ do
      -- Each clone( layer used to parse its operand once as a clone-with
      -- argument, fail at the missing comma, then parse it again as a
      -- parenthesized operand: 2^n work. At 40 layers that never finishes,
      -- so the timeout turns a regression into a failure, not a hang.
      let depth = 40 :: Int
          nested = T.replicate depth "clone(" <> "$x" <> T.replicate depth ")"
          cloneDepth :: Expr a -> Int
          cloneDepth = \case
            ExprClone _ inner Nothing -> 1 + cloneDepth inner
            ExprVar _ (SimpleVar _ (VarName _ "x")) -> 0
            _ -> -1000
          bounded :: String -> Either ParseError a -> IO a
          bounded name parsed =
            timeout 2000000 (evaluate parsed) >>= \case
              Nothing -> assertFailure (name ++ ": did not finish within 2s (Issue #410)")
              Just (Left err) -> assertFailure (name ++ ": " ++ show (formatParseError err))
              Just (Right a) -> pure a
      expr <- bounded "parseExpression" (parseExpression "issue410.php" nested)
      assertEqual "parseExpression clone depth" depth (cloneDepth expr)
      prog <- bounded "parseProgram"
        (parseProgram "issue410.php" ("<?php\n// lead\n$y = " <> nested <> "; // tail\n"))
      case prog of
        Program _ [StmtExpr _ (ExprAssign _ _ _ rhs)] ->
          assertEqual "parseProgram clone depth" depth (cloneDepth rhs)
        other -> assertFailure ("Expected one assignment statement, got: " ++ show other)

  , testCase "Parenthesized clone operands and clone-with share one parse (Issue #410)" $ do
      let varNamed name = \case
            ExprVar _ (SimpleVar _ (VarName _ n)) -> n == name
            _ -> False
      case parseExpression "issue410.php" "clone(clone($x), $m)" of
        Right (ExprClone _ (ExprClone _ x Nothing) (Just m))
          | varNamed "x" x && varNamed "m" m -> pure ()
        other -> assertFailure ("Expected clone-with of a nested clone, got: " ++ show other)
      case parseExpression "issue410.php" "clone(clone($x, $m))" of
        Right (ExprClone _ (ExprClone _ x (Just m)) Nothing)
          | varNamed "x" x && varNamed "m" m -> pure ()
        other -> assertFailure ("Expected clone of a clone-with, got: " ++ show other)
      case parseExpression "issue410.php" "clone($obj,)" of
        Right (ExprClone _ obj Nothing) | varNamed "obj" obj -> pure ()
        other -> assertFailure ("Expected clone-with without payload, got: " ++ show other)
      -- A parenthesized operand keeps the parentheses' span, and postfix
      -- operators still bind inside the clone (Issues #28, #395).
      case parseExpression "issue410.php" "clone ( $x )[0]->p" of
        Right (ExprClone sp (ExprPropertyFetch fetchSp (ExprArrayAccess _ x _) _) Nothing)
          | varNamed "x" x -> do
              assertEqual "clone span start" 0 (posOffset (spanStart (annValue sp)))
              assertEqual "operand starts at the opening parenthesis" 6 (posOffset (spanStart (annValue fetchSp)))
        other -> assertFailure ("Expected clone of a postfix chain, got: " ++ show other)
      case parseExpression "issue410.php" "clone (int) $x" of
        Right (ExprClone _ (ExprCast _ CastInt x) Nothing) | varNamed "x" x -> pure ()
        other -> assertFailure ("Expected clone of a cast, got: " ++ show other)
      -- Each comment is attached exactly once. The abandoned clone-with
      -- attempt used to drop a comment before the parenthesis and to
      -- record one before the closing parenthesis twice.
      forM_ [ "<?php $y = clone(/* c */ $x);", "<?php $y = clone(/* c */ $x, $m);"
            , "<?php $y = clone /* c */ ($x);", "<?php $y = clone ( $x /* c */ )->p;" ] $ \src ->
        case parseProgram "issue410.php" src of
          Right prog ->
            assertEqual (T.unpack src ++ ": comment attachments") 1
              (T.count "CommentBlock \" c \"" (T.pack (show prog)))
          Left err -> assertFailure (show (formatParseError err))
      forM_ ["clone($x, $m", "clone($x, /* c */", "clone($a, $b, $c)", "clone(", "clone($obj, with: [])"] $ \src ->
        case parseExpression "issue410.php" src of
          Left _ -> pure ()
          Right expr -> assertFailure (T.unpack src ++ ": expected a parse error, got: " ++ show expr)

  , testCase "Throw expression in coalescing and ternary" $ do
      let src1 = "$value ?? throw new InvalidArgumentException('Missing value')"
          src2 = "$ready ? $go : throw new RuntimeException('Not ready')"
      assertParsesOkExpr src1
      assertParsesOkExpr src2

  , testCase "Ternary assignment RHS in false branches (Issue #369)" $ do
      forM_
        ([ ("$l ?: $l = $a ? 1 : 2", "$l ?: ($l = ($a ? 1 : 2))")
        , ("$c ? 1 : $l = $a ? 1 : 2", "$c ? 1 : ($l = ($a ? 1 : 2))")
        , ("$l ?: $l = $b = $a ? 1 : 2", "$l ?: ($l = ($b = ($a ? 1 : 2)))")
        ] ++
        [ (outer <> "$l " <> op <> " $a ? 1 : 2",
           outer <> "($l " <> op <> " ($a ? 1 : 2))")
        | outer <- ["$l ?: ", "$c ? 1 : "]
        , op <- ["+=", "-=", "*=", "**=", "/=", "%=", ".=", "&=", "|=", "^=", "<<=", ">>=", "??="]
        ]) $ \(src, expected) -> do
          let program expr = "<?php " <> expr <> ";"
          case (parseProgram "issue369.php" (program src),
                parseProgram "issue369.php" (program expected)) of
            (Right ast, Right expectedAst) -> do
              assertEqual (T.unpack src ++ ": assignment RHS shape")
                (stripAnnotations expectedAst) (stripAnnotations ast)
              case parseProgram "issue369.php" (prettyPrint ast) of
                Left err -> assertFailure (show (formatParseError err))
                Right reparsed -> assertEqual (T.unpack src ++ ": round trip")
                  (stripAnnotations ast) (stripAnnotations reparsed)
            (actual, expectedResult) -> assertFailure
              (T.unpack src ++ ": " ++ show (actual, expectedResult))

  , testGroup "Unparenthesized nested ternaries (Issue #280)"
      [ testCase "rejects a nested false branch without parentheses" $ do
          let src = "<?php 1 ? 1 : 0 ? 1 : 0;"
          case parseProgram "issue280.php" src of
            Left _ -> pure ()
            Right prog -> assertFailure ("expected parse failure, got: " ++ show prog)

      , testCase "accepts valid ternary nesting and short ternaries" $ do
          forM_
            [ "<?php 1 ? 1 : 0;"
            , "<?php 1 ? 0 ? 1 : 0 : 1;"
            , "<?php 1 ? 1 : (0 ? 1 : 0);"
            , "<?php (1 ? 1 : 0) ? 1 : 0;"
            , "<?php $x = 1 ?: 0;"
            , "<?php $x = 1 ?: 0 ?: 2;"
            , "<?php $x = 1 ? 0 ?: 1 : 2;"
            , "<?php $x = 1 ? 2 : throw new RuntimeException();"
            ] $ \src ->
              case parseProgram "issue280.php" src of
                Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
                Right _ -> pure ()

      , testCase "pretty-printing parenthesized nesting remains parseable" $ do
          case parseExpression "issue280.php" "1 ? 1 : (0 ? 1 : 0)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              let printed = prettyPrintExpr expr
              assertBool "nested ternary is parenthesized" ("(" `T.isInfixOf` printed)
              case parseExpression "issue280.php" printed of
                Left err -> assertFailure (T.unpack printed ++ ": " ++ show (formatParseError err))
                Right _ -> pure ()
      ]

  , testCase "Array unpacking with spread: [...$first, 'middle', ...$second]" $ do
      let src = "[...$first, 'middle', ...$second]"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprArray _ items) -> do
          assertEqual "item count" 3 (length items)
          assertEqual "unpacks" [True, False, True] (map itemUnpack items)
        other -> assertFailure ("Expected ExprArray, got: " ++ show other)

  , testCase "Numeric literals: underscores, hex, binary, octal, floats" $ do
      let tests =
            [ ("1_000_000", 1000000)
            , ("0x1A_3F", 0x1A3F)
            , ("0b1010_0101", 165)
            , ("0o755", 493)
            , ("0755", 493)
            ]
      mapM_ (\(s, expectedVal) ->
        case parseExpression "test.php" s of
          Right (ExprLit _ (LitInt _ val _)) ->
            assertEqual ("Value for " ++ show s) expectedVal val
          other -> assertFailure ("Failed on " ++ show s ++ ": " ++ show other)) tests

      let floatTests =
            [ ("1e5", 100000.0)
            , ("2E+3", 2000.0)
            , ("1.5e-2", 0.015)
            , ("3.14_15", 3.1415)
            ]
      mapM_ (\(s, expectedVal) ->
        case parseExpression "test.php" s of
          Right (ExprLit _ (LitFloat _ val _)) ->
            assertEqual ("Value for " ++ show s) expectedVal val
          other -> assertFailure ("Failed on float " ++ show s ++ ": " ++ show other)) floatTests

  , testCase "legacy octal literal with a digit 8 or 9 is rejected, as in PHP (Issue #241)" $
      forM_ [ "<?php echo 08;" :: Text
            , "<?php echo 09;"
            , "<?php echo 0_8;"
            , "<?php echo 080;"
            , "<?php echo 0128;"
            , "<?php echo 08_1;"
            , "<?php echo 0009;"
            ] $ \src ->
        case parseProgram "test.php" src of
          Left _ -> pure ()
          Right p -> assertFailure ("Expected " ++ show src ++ " to be rejected, got: " ++ show p)

  , testCase "leading-zero literals PHP accepts still parse (Issue #241)" $ do
      forM_ [ ("0", 0, "0"), ("00", 0, "00"), ("07", 7, "07"), ("010", 8, "010"), ("0_1", 1, "0_1") ] $
        \(s, expectedVal, expectedRaw) ->
          case parseExpression "test.php" s of
            Right (ExprLit _ (LitInt _ val raw)) -> do
              assertEqual ("Value for " ++ show s) expectedVal val
              assertEqual ("Raw for " ++ show s) expectedRaw raw
            other -> assertFailure ("Failed on " ++ show s ++ ": " ++ show other)
      -- A leading zero is only octal for an integer; these are decimal floats.
      forM_ [ ("08.5", 8.5), ("09e1", 90.0) ] $ \(s, expectedVal) ->
        case parseExpression "test.php" s of
          Right (ExprLit _ (LitFloat _ val _)) -> assertEqual ("Value for " ++ show s) expectedVal val
          other -> assertFailure ("Failed on float " ++ show s ++ ": " ++ show other)

  , testCase "Float literals with a trailing dot and exponent (Issue #86)" $ do
      -- Each case: source, PHP's value, and the raw text the AST must keep
      -- (the original spelling, never a normalized form like "1.e+2").
      let cases =
            [ ("1.e2", 100.0, "1.e2")
            , ("1.e+2", 100.0, "1.e+2")
            , ("1.e-2", 0.01, "1.e-2")
            , ("1.E2", 100.0, "1.E2")
            , ("1_0.e2", 1000.0, "1_0.e2")
            , ("1e2", 100.0, "1e2")
            , ("2E3", 2000.0, "2E3")
            , (".5e2", 50.0, ".5e2")
            , ("1.5", 1.5, "1.5")
            , (".5", 0.5, ".5")
            , ("5.", 5.0, "5.")
            ]
      mapM_ (\(s, expectedVal, expectedRaw) ->
        case parseProgram "test.php" ("<?php return " <> s <> ";") of
          Left err -> assertFailure ("Failed on float " ++ show s ++ ": " ++ show (formatParseError err))
          Right (Program _ [StmtReturn _ (Just (ExprLit _ (LitFloat _ val raw)))] ) -> do
            assertEqual ("Value for " ++ show s) expectedVal val
            assertEqual ("Raw text for " ++ show s) expectedRaw raw
          other -> assertFailure ("Expected float " ++ show s ++ ", got: " ++ show other)) cases

  , testCase "Float literal parser rejects tokens starting with an underscore as float literals (Issue #113)" $ do
      case parseProgram "test.php" "<?php _1e2();" of
        Right (Program _ [StmtExpr _ (ExprCall _ (ExprConstFetch _ (QualifiedName _ NameUnqualified ["_1e2"])) _)]) -> pure ()
        other -> assertFailure ("Expected call to identifier _1e2, got: " ++ show other)

      case parseProgram "test.php" "<?php $x = 1._0;" of
        Left _ -> pure ()
        Right other -> assertFailure ("Expected parse error for 1._0, got: " ++ show other)

      -- PHP scans _1.0 as the identifier _1 followed by the float .0 (Issue #347).
      assertRejectsProgram "<?php $x = _1.0;"

      let validFloats =
            [ ("1_000.5", 1000.5, "1_000.5")
            , ("1e10", 1e10, "1e10")
            , ("0.5", 0.5, "0.5")
            , ("1.5e-3", 1.5e-3, "1.5e-3")
            , ("1_0.0", 10.0, "1_0.0")
            ]
      mapM_ (\(s, expectedVal, expectedRaw) ->
        case parseProgram "test.php" ("<?php return " <> s <> ";") of
          Left err -> assertFailure ("Failed on valid float " ++ show s ++ ": " ++ show (formatParseError err))
          Right (Program _ [StmtReturn _ (Just (ExprLit _ (LitFloat _ val raw)))] ) -> do
            assertEqual ("Value for " ++ show s) expectedVal val
            assertEqual ("Raw text for " ++ show s) expectedRaw raw
          other -> assertFailure ("Expected float " ++ show s ++ ", got: " ++ show other)) validFloats

      case parseProgram "test.php" "<?php return 1_000;" of
        Left err -> assertFailure ("Failed on valid int 1_000: " ++ show (formatParseError err))
        Right (Program _ [StmtReturn _ (Just (ExprLit _ (LitInt _ val raw)))] ) -> do
          assertEqual "Value for 1_000" 1000 val
          assertEqual "Raw text for 1_000" "1_000" raw
        other -> assertFailure ("Expected int 1_000, got: " ++ show other)

  , testCase "Incomplete base-prefixed integer literals are rejected (Issue #85)" $ do
      let incomplete = ["0x", "0b", "0o"]
      mapM_ (\s -> case parseProgram "test.php" ("<?php $x = " <> s <> ";") of
        Right r -> assertFailure ("Expected parse error for " ++ show s ++ ", got: " ++ show r)
        Left _ -> pure ()) incomplete

      let validTests =
            [ ("0x1", 1)
            , ("0x7fF", 2047)
            , ("0b1", 1)
            , ("0b1010", 10)
            , ("0o7", 7)
            , ("0o755", 493)
            , ("0xFF_FF", 65535)
            ]
      mapM_ (\(s, expectedVal) ->
        case parseExpression "test.php" s of
          Right (ExprLit _ (LitInt _ val _)) ->
            assertEqual ("Value for " ++ show s) expectedVal val
          other -> assertFailure ("Failed on " ++ show s ++ ": " ++ show other)) validTests

  , testCase "Heredoc and Nowdoc flexible syntax" $ do
      let hereSrc = "<<<EOF\nHello World\nEOF"
          nowSrc = "<<<'NOW'\nSingle $quoted raw\nNOW"
      case parseExpression "test.php" hereSrc of
        Right (ExprLit _ (LitHeredoc _ "EOF" _ False _)) -> pure ()
        other -> assertFailure ("Heredoc failed: " ++ show other)

      case parseExpression "test.php" nowSrc of
        Right (ExprLit _ (LitHeredoc _ "NOW" _ True _)) -> pure ()
        other -> assertFailure ("Nowdoc failed: " ++ show other)

      let doubleQuotedHereSrc = "<<<\"EOF\"\nDouble quoted heredoc\nEOF"
      case parseExpression "test.php" doubleQuotedHereSrc of
        Right (ExprLit _ (LitHeredoc _ "EOF" _ False _)) -> pure ()
        other -> assertFailure ("Double-quoted Heredoc failed: " ++ show other)

  , testCase "Heredoc and nowdoc lines starting with closing tag prefix" $ do
      let hereSrc = "<<<EOF\nEOF_MORE\nEOF"
      case parseExpression "test.php" hereSrc of
        Right (ExprLit _ (LitHeredoc _ "EOF" content False _)) ->
          assertEqual "content matches" "EOF_MORE" content
        other -> assertFailure ("Heredoc prefix in body failed: " ++ show other)

      let nowSrc = "<<<'NOW'\nNOW_MORE\nNOW123\nNOW"
      case parseExpression "test.php" nowSrc of
        Right (ExprLit _ (LitHeredoc _ "NOW" content True _)) ->
          assertEqual "nowdoc content matches" "NOW_MORE\nNOW123" content
        other -> assertFailure ("Nowdoc prefix in body failed: " ++ show other)

      let indentedSrc = "<<<EOF\n    EOF_MORE\n    EOF123\n    EOF"
      case parseExpression "test.php" indentedSrc of
        Right (ExprLit _ (LitHeredoc _ "EOF" content False _)) ->
          assertEqual "indented content matches" "EOF_MORE\nEOF123" content
        other -> assertFailure ("Indented heredoc prefix in body failed: " ++ show other)

      let doubleQuotedSrc = "<<<\"EOF\"\nEOF_MORE\nEOF"
      case parseExpression "test.php" doubleQuotedSrc of
        Right (ExprLit _ (LitHeredoc _ "EOF" content False _)) ->
          assertEqual "double quoted heredoc content matches" "EOF_MORE" content
        other -> assertFailure ("Double quoted heredoc prefix in body failed: " ++ show other)

  , testCase "Interpolating heredoc bodies parse into string parts (Issue #234)" $ do
      case parseExpression "test.php" "<<<EOF\n    a $v\n\n      {$o->p}\\\"\n    EOF" of
        Right (ExprLit _ (LitHeredocInterpolated _ "EOF" parts)) -> case parts of
          [ StrLit "a "
           , StrExpr (ExprVar _ (SimpleVar _ (VarName _ "v")))
           , StrLit "\n\n  "
           , StrExpr (ExprPropertyFetch _ _ _)
           , StrLit "\\\""
           ] -> pure ()
          _ -> assertFailure ("Unexpected heredoc parts: " ++ show parts)
        other -> assertFailure ("Expected LitHeredocInterpolated, got: " ++ show other)

      case parseExpression "test.php" "<<<EOF\na\\\"b\n\nEOF" of
        Right (ExprLit _ (LitHeredoc _ "EOF" content False _)) ->
          assertEqual "backslash-quote is not an escape, blank last line kept" "a\\\"b\n" content
        other -> assertFailure ("Expected LitHeredoc, got: " ++ show other)

  , testCase "Unterminated heredoc or nowdoc terminates with a parse error (Issue #84)" $ do
      -- The heredoc scanner used to loop forever at end of input. Bound each
      -- case with an in-process timeout so a regression fails instead of
      -- hanging the suite; a healthy parse is far faster than this bound.
      let check :: String -> Maybe (Either ParseError a) -> Assertion
          check name = \case
            Nothing -> assertFailure (name ++ ": did not terminate within 2s (Issue #84 loop)")
            Just (Left err) ->
              unless (any (T.isInfixOf "heredoc") (errorExpected err)) $
                assertFailure (name ++ ": error does not mention the heredoc end: "
                               ++ show (formatParseError err))
            Just (Right _) -> assertFailure (name ++ ": parsed, but unterminated heredoc must fail")
      check "heredoc via parseExpression" =<<
        timeout 2000000 (evaluate (parseExpression "issue84.php" "<<<TAG\ncontent"))
      check "nowdoc via parseExpression" =<<
        timeout 2000000 (evaluate (parseExpression "issue84.php" "<<<'TAG'\ncontent"))
      check "heredoc via parseProgram" =<<
        timeout 2000000 (evaluate (parseProgram "issue84.php" "<?php $x = <<<TAG\ncontent"))

  , testCase "Generators: yield, yield key => val, yield from" $ do
      assertParsesOkExpr "yield"
      assertParsesOkExpr "yield $value"
      assertParsesOkExpr "yield $key => $value"
      assertParsesOkExpr "yield from $generator"

  , testCase "Closures and Arrow functions" $ do
      let fnSrc = "fn(int $x, int $y): int => $x + $y"
          closureSrc = "function ($a) use ($b, &$c): void { return; }"
      assertParsesOkExpr fnSrc
      assertParsesOkExpr closureSrc

  , testCase "Arrow function body precedence: fn($x) => $x == 1 and fn($x) => $x && $y" $ do
      let src = "fn($x) => $x == 1"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprArrowFunction _ _ _ _ _ _ body) -> case body of
          ExprBinary _ OpEq _ _ -> pure ()
          other -> assertFailure ("Expected ExprBinary OpEq in arrow body, got: " ++ show other)
        Right other -> assertFailure ("Expected ExprArrowFunction, got: " ++ show other)

  , testCase "Null coalescing assignment operator: $a ??= $b" $ do
      let src = "$a ??= $b"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          assertEqual "pretty-printed representation" "$a ??= $b" (prettyPrintExpr expr)

  , testCase "Array access on cast expression requires parentheses: ((int)$x)[0]" $ do
      let expr = ExprArrayAccess () (ExprCast () CastInt (ExprVar () (SimpleVar () (VarName () "x")))) (Just (ExprLit () (LitInt () 0 "0")))
          printed = prettyPrintExpr expr
      assertEqual "pretty printed" "((int)$x)[0]" printed
      case parseExpression "test.php" printed of
        Left err -> assertFailure (show (formatParseError err))
        Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

  , testCase "Double unary minus does not merge into pre-decrement: - (-$x)" $ do
      let expr = ExprUnary () OpUnaryMinus (ExprUnary () OpUnaryMinus (ExprVar () (SimpleVar () (VarName () "x"))))
          printed = prettyPrintExpr expr
      assertEqual "pretty printed" "- -$x" printed
      case parseExpression "test.php" printed of
        Left err -> assertFailure (show (formatParseError err))
        Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

  , testCase "Dynamic class instantiation using variable: new $c()" $ do
      let src = "new $c()"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprNew _ (ClassTargetExpr (ExprVar _ (SimpleVar _ (VarName _ "c")))) [] ->
              pure ()
            other -> assertFailure ("Expected ExprNew with dynamic variable ClassTargetExpr, got: " ++ show other)
          assertEqual "pretty printed" "new $c()" (prettyPrintExpr expr)
          case parseExpression "test.php" (prettyPrintExpr expr) of
            Left err2 -> assertFailure (show (formatParseError err2))
            Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

  , testCase "Dynamic class instantiation without parentheses: new $c" $ do
      let src = "new $c"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprNew _ (ClassTargetExpr (ExprVar _ (SimpleVar _ (VarName _ "c")))) [] ->
            pure ()
          other -> assertFailure ("Expected ExprNew without parens, got: " ++ show other)

  , testCase "Dynamic class instantiation with property fetch: new $this->serviceClass()" $ do
      let src = "new $this->serviceClass()"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprNew _ (ClassTargetExpr (ExprPropertyFetch _ (ExprVar _ (SimpleVar _ (VarName _ "this"))) (MemberIdent (Ident _ "serviceClass")))) [] ->
              pure ()
            other -> assertFailure ("Expected ExprNew with property fetch ClassTargetExpr, got: " ++ show other)
          assertEqual "pretty printed" "new $this->serviceClass()" (prettyPrintExpr expr)
          case parseExpression "test.php" (prettyPrintExpr expr) of
            Left err2 -> assertFailure (show (formatParseError err2))
            Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

  , testCase "Dynamic class instantiation with array access: new $classes[0]('arg')" $ do
      let src = "new $classes[0]('arg')"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprNew _ (ClassTargetExpr (ExprArrayAccess _ (ExprVar _ (SimpleVar _ (VarName _ "classes"))) (Just (ExprLit _ (LitInt _ 0 "0"))))) [Arg _ Nothing (ExprLit _ (LitString _ "arg" "'arg'")) False] ->
            pure ()
          other -> assertFailure ("Expected ExprNew with array access ClassTargetExpr, got: " ++ show other)

  , testCase "Dynamic class instantiation with static property: new Foo::$class()" $ do
      let src = "new Foo::$class()"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprNew _ (ClassTargetExpr (ExprStaticPropertyFetch _ (ClassTargetName (QualifiedName _ NameUnqualified ["Foo"])) (VarName _ "class"))) [] ->
              pure ()
            other -> assertFailure ("Expected ExprNew with static property ClassTargetExpr, got: " ++ show other)
          assertEqual "pretty printed" "new Foo::$class()" (prettyPrintExpr expr)

  , testCase "Dynamic class instantiation with method chaining: new $c()->process()" $ do
      let src = "new $c()->process()"
      case parseExpression "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> case expr of
          ExprMethodCall _ (ExprNew _ (ClassTargetExpr (ExprVar _ (SimpleVar _ (VarName _ "c")))) []) (MemberIdent (Ident _ "process")) (ArgsList []) ->
            pure ()
          other -> assertFailure ("Expected ExprMethodCall on dynamic ExprNew, got: " ++ show other)

  , testCase "Issue #8 reproducer: parseProgram with $obj = new $c();" $ do
      let src = "<?php\n$obj = new $c();\n"
      case parseProgram "test.php" src of
        Left err -> assertFailure (show (formatParseError err))
        Right (Program _ stmts) -> case stmts of
          [StmtExpr _ (ExprAssign _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (ExprNew _ (ClassTargetExpr (ExprVar _ (SimpleVar _ (VarName _ "c")))) []))] ->
            pure ()
          other -> assertFailure ("Expected StmtExpr with ExprAssign and dynamic ExprNew, got: " ++ show other)

  , testCase "Variable-variable syntax: $$var and $$$var (Issue #35)" $ do
      case parseExpression "test.php" "$$x" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprVar _ (DynamicVar _ (ExprVar _ (SimpleVar _ (VarName _ "x")))) -> pure ()
            other -> assertFailure ("Expected ExprVar DynamicVar SimpleVar, got: " ++ show other)
          assertEqual "pretty printed $$x" "$$x" (prettyPrintExpr expr)

      case parseExpression "test.php" "$$$x" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprVar _ (DynamicVar _ (ExprVar _ (DynamicVar _ (ExprVar _ (SimpleVar _ (VarName _ "x")))))) -> pure ()
            other -> assertFailure ("Expected nested DynamicVar, got: " ++ show other)
          assertEqual "pretty printed $$$x" "$$$x" (prettyPrintExpr expr)

      case parseExpression "test.php" "$x" of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprVar _ (SimpleVar _ (VarName _ "x"))) -> pure ()
        other -> assertFailure ("Expected SimpleVar, got: " ++ show other)

      case parseExpression "test.php" "${$x}" of
        Left err -> assertFailure (show (formatParseError err))
        Right (ExprVar _ (DynamicVar _ (ExprVar _ (SimpleVar _ (VarName _ "x"))))) -> pure ()
        other -> assertFailure ("Expected DynamicVar, got: " ++ show other)

      case parseExpression "test.php" "$$$$x" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          assertEqual "pretty printed $$$$x" "$$$$x" (prettyPrintExpr expr)

      case parseExpression "test.php" "${'prefix_' . $name}" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          assertEqual "pretty printed complex dynamic var" "${('prefix_' . $name)}" (prettyPrintExpr expr)

      case parseExpression "test.php" "$$obj->prop" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprPropertyFetch _ (ExprVar _ (DynamicVar _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))))) (MemberIdent (Ident _ "prop")) -> pure ()
            other -> assertFailure ("Expected ExprPropertyFetch on DynamicVar, got: " ++ show other)
          assertEqual "pretty printed $$obj->prop" "$$obj->prop" (prettyPrintExpr expr)

      case parseExpression "test.php" "$$arr['key']" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprArrayAccess _ (ExprVar _ (DynamicVar _ (ExprVar _ (SimpleVar _ (VarName _ "arr"))))) (Just (ExprLit _ (LitString _ "key" _))) -> pure ()
            other -> assertFailure ("Expected ExprArrayAccess on DynamicVar, got: " ++ show other)
          assertEqual "pretty printed $$arr['key']" "$$arr['key']" (prettyPrintExpr expr)

      case parseExpression "test.php" "new $$c()" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprNew _ (ClassTargetExpr (ExprVar _ (DynamicVar _ (ExprVar _ (SimpleVar _ (VarName _ "c")))))) [] -> pure ()
            other -> assertFailure ("Expected ExprNew with DynamicVar, got: " ++ show other)
          assertEqual "pretty printed new $$c()" "new $$c()" (prettyPrintExpr expr)

  , testGroup "Attributes on closures and arrow functions (Issue #34)"
      [ testCase "Arrow function with attribute: #[Test] fn() => 1" $ do
          case parseExpression "test.php" "#[Test] fn() => 1" of
            Left err -> assertFailure ("#[Test] fn() => 1 failed: " ++ show (formatParseError err))
            Right expr -> do
              case expr of
                ExprArrowFunction _ attrs _ _ _ _ _ ->
                  assertEqual "arrow function attrs" 1 (length attrs)
                other -> assertFailure ("Expected ExprArrowFunction, got: " ++ show other)
              let printed = prettyPrintExpr expr
              assertEqual "pretty printed #[Test] fn() => 1" "#[Test]\nfn () => 1" printed
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      , testCase "Arrow function parameter with attribute: fn(#[SensitiveParameter] $pass) => $pass" $ do
          case parseExpression "test.php" "fn(#[SensitiveParameter] $pass) => $pass" of
            Left err -> assertFailure ("fn(#[SensitiveParameter] $pass) => $pass failed: " ++ show (formatParseError err))
            Right expr -> do
              case expr of
                ExprArrowFunction _ _ _ _ [p] _ _ ->
                  assertEqual "arrow param attrs" 1 (length (paramAttrs p))
                other -> assertFailure ("Expected ExprArrowFunction with 1 param, got: " ++ show other)
              let printed = prettyPrintExpr expr
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      , testCase "Closure with attribute: #[Inline] function() {}" $ do
          case parseExpression "test.php" "#[Inline] function() {}" of
            Left err -> assertFailure ("#[Inline] function() {} failed: " ++ show (formatParseError err))
            Right expr -> do
              case expr of
                ExprClosure _ attrs _ _ _ _ _ _ ->
                  assertEqual "closure attrs" 1 (length attrs)
                other -> assertFailure ("Expected ExprClosure, got: " ++ show other)
              let printed = prettyPrintExpr expr
              assertEqual "pretty printed #[Inline] function() {}" "#[Inline]\nfunction () {\n    \n}" printed
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      , testCase "Closure parameter with attribute: function(#[SensitiveParameter] $pass) {}" $ do
          case parseExpression "test.php" "function(#[SensitiveParameter] $pass) {}" of
            Left err -> assertFailure ("function(#[SensitiveParameter] $pass) {} failed: " ++ show (formatParseError err))
            Right expr -> do
              case expr of
                ExprClosure _ _ _ _ [p] _ _ _ ->
                  assertEqual "closure param attrs" 1 (length (paramAttrs p))
                other -> assertFailure ("Expected ExprClosure with 1 param, got: " ++ show other)
              let printed = prettyPrintExpr expr
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      , testCase "Static arrow function with attributes: #[Attr] static fn() => 1" $ do
          case parseExpression "test.php" "#[Attr] static fn() => 1" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprArrowFunction _ attrs _ isStat _ _ _ -> do
                  assertEqual "attrs" 1 (length attrs)
                  assertBool "isStatic" isStat
                other -> assertFailure ("Expected ExprArrowFunction, got: " ++ show other)
              let printed = prettyPrintExpr expr
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      , testCase "Static closure with attributes: static #[Attr] function() {}" $ do
          case parseExpression "test.php" "static #[Attr] function() {}" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprClosure _ attrs _ isStat _ _ _ _ -> do
                  assertEqual "attrs" 1 (length attrs)
                  assertBool "isStatic" isStat
                other -> assertFailure ("Expected ExprClosure, got: " ++ show other)
              let printed = prettyPrintExpr expr
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      , testCase "Multiple attribute groups and trailing comma: #[A, B,] #[C] fn(#[D] $x): int => $x" $ do
          let src = "#[A, B,] #[C] fn(#[D] $x): int => $x"
          case parseExpression "test.php" src of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprArrowFunction _ attrs _ _ [p] _ _ -> do
                  assertEqual "arrow function attr groups" 2 (length attrs)
                  assertEqual "param attr groups" 1 (length (paramAttrs p))
                other -> assertFailure ("Expected ExprArrowFunction, got: " ++ show other)
              let printed = prettyPrintExpr expr
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)
      ]
  , testCase "Variable property fetch and method call syntax: $obj->$prop and $obj->$method() (Issue #30)" $ do
      case parseExpression "test.php" "$obj->$prop" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprPropertyFetch _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (MemberExpr (ExprVar _ (SimpleVar _ (VarName _ "prop")))) -> pure ()
            other -> assertFailure ("Expected ExprPropertyFetch with MemberExpr, got: " ++ show other)
          assertEqual "pretty printed $obj->$prop" "$obj->$prop" (prettyPrintExpr expr)
          case parseExpression "test.php" (prettyPrintExpr expr) of
            Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
            Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      case parseExpression "test.php" "$obj->$method()" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprMethodCall _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (MemberExpr (ExprVar _ (SimpleVar _ (VarName _ "method")))) (ArgsList []) -> pure ()
            other -> assertFailure ("Expected ExprMethodCall with MemberExpr, got: " ++ show other)
          assertEqual "pretty printed $obj->$method()" "$obj->$method()" (prettyPrintExpr expr)
          case parseExpression "test.php" (prettyPrintExpr expr) of
            Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
            Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      case parseExpression "test.php" "$obj?->$prop" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprNullsafePropertyFetch _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (MemberExpr (ExprVar _ (SimpleVar _ (VarName _ "prop")))) -> pure ()
            other -> assertFailure ("Expected ExprNullsafePropertyFetch with MemberExpr, got: " ++ show other)
          assertEqual "pretty printed $obj?->$prop" "$obj?->$prop" (prettyPrintExpr expr)
          case parseExpression "test.php" (prettyPrintExpr expr) of
            Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
            Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      case parseExpression "test.php" "$obj?->$method()" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          case expr of
            ExprNullsafeMethodCall _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (MemberExpr (ExprVar _ (SimpleVar _ (VarName _ "method")))) (ArgsList []) -> pure ()
            other -> assertFailure ("Expected ExprNullsafeMethodCall with MemberExpr, got: " ++ show other)
          assertEqual "pretty printed $obj?->$method()" "$obj?->$method()" (prettyPrintExpr expr)
          case parseExpression "test.php" (prettyPrintExpr expr) of
            Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
            Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

      case parseExpression "test.php" "$obj->$$prop" of
        Left err -> assertFailure (show (formatParseError err))
        Right expr -> do
          assertEqual "pretty printed $obj->$$prop" "$obj->$$prop" (prettyPrintExpr expr)
          case parseExpression "test.php" (prettyPrintExpr expr) of
            Left err2 -> assertFailure ("Reparse failed: " ++ show (formatParseError err2))
            Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

  , testGroup "Issue 19: late static binding"
      [ testCase "static::bar() parses as a static method call with target static" $ do
          case parseExpression "test.php" "static::bar()" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprStaticCall _ (ClassTargetName (QualifiedName _ NameUnqualified ["static"])) (MemberIdent (Ident _ "bar")) (ArgsList []) ->
                  pure ()
                other -> assertFailure ("Expected ExprStaticCall with target static, got: " ++ show other)
              assertEqual "pretty printed" "static::bar()" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "static::$foo parses as a static property fetch with target static" $ do
          case parseExpression "test.php" "static::$foo" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprStaticPropertyFetch _ (ClassTargetName (QualifiedName _ NameUnqualified ["static"])) (VarName _ "foo") ->
                  pure ()
                other -> assertFailure ("Expected ExprStaticPropertyFetch with target static, got: " ++ show other)
              assertEqual "pretty printed" "static::$foo" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "static::CONSTANT parses as a class constant fetch with target static" $ do
          case parseExpression "test.php" "static::CONSTANT" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprClassConstFetch _ (ClassTargetName (QualifiedName _ NameUnqualified ["static"])) (ConstNameIdent (Ident _ "CONSTANT")) ->
                  pure ()
                other -> assertFailure ("Expected ExprClassConstFetch with target static, got: " ++ show other)
              assertEqual "pretty printed" "static::CONSTANT" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "static::class parses as a class constant fetch with target static" $ do
          case parseExpression "test.php" "static::class" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprClassConstFetch _ (ClassTargetName (QualifiedName _ NameUnqualified ["static"])) (ConstNameIdent (Ident _ "class")) ->
                  pure ()
                other -> assertFailure ("Expected static::class, got: " ++ show other)
              assertEqual "pretty printed" "static::class" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "new static() parses as ExprNew with target static" $ do
          case parseExpression "test.php" "new static()" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprNew _ (ClassTargetName (QualifiedName _ NameUnqualified ["static"])) [] ->
                  pure ()
                other -> assertFailure ("Expected ExprNew with target static, got: " ++ show other)
              assertEqual "pretty printed" "new static()" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "new static parses as ExprNew with target static" $ do
          case parseExpression "test.php" "new static" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprNew _ (ClassTargetName (QualifiedName _ NameUnqualified ["static"])) [] ->
                  pure ()
                other -> assertFailure ("Expected ExprNew with target static, got: " ++ show other)
              assertEqual "pretty printed" "new static()" (prettyPrintExpr expr)
              assertRoundTripExpr expr
      ]
  , testGroup "Issue 20 reproducer: language construct expressions"
      [ testCase "isset($x) and isset($x, $y) parse into ExprIsset" $ do
          case parseExpression "test.php" "isset($x)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprIsset _ [ExprVar _ (SimpleVar _ (VarName _ "x"))] -> pure ()
                other -> assertFailure ("Expected ExprIsset, got: " ++ show other)
              assertEqual "pretty printed" "isset($x)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "isset($x, $y)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprIsset _ [ExprVar _ (SimpleVar _ (VarName _ "x")), ExprVar _ (SimpleVar _ (VarName _ "y"))] -> pure ()
                other -> assertFailure ("Expected ExprIsset with 2 args, got: " ++ show other)
              assertEqual "pretty printed" "isset($x, $y)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "empty($x) parses into ExprEmpty" $ do
          case parseExpression "test.php" "empty($x)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprEmpty _ (ExprVar _ (SimpleVar _ (VarName _ "x"))) -> pure ()
                other -> assertFailure ("Expected ExprEmpty, got: " ++ show other)
              assertEqual "pretty printed" "empty($x)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "eval($code) parses into ExprEval" $ do
          case parseExpression "test.php" "eval('$a = 1;')" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprEval _ (ExprLit _ (LitString _ "$a = 1;" _)) -> pure ()
                other -> assertFailure ("Expected ExprEval, got: " ++ show other)
              assertEqual "pretty printed" "eval('$a = 1;')" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "include and include_once parse into ExprInclude" $ do
          case parseExpression "test.php" "include 'file.php'" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprInclude _ IncInclude (ExprLit _ (LitString _ "file.php" _)) -> pure ()
                other -> assertFailure ("Expected ExprInclude IncInclude, got: " ++ show other)
              assertEqual "pretty printed" "include 'file.php'" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "include_once 'file.php'" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprInclude _ IncIncludeOnce (ExprLit _ (LitString _ "file.php" _)) -> pure ()
                other -> assertFailure ("Expected ExprInclude IncIncludeOnce, got: " ++ show other)
              assertEqual "pretty printed" "include_once 'file.php'" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "require and require_once parse into ExprInclude" $ do
          case parseExpression "test.php" "require 'file.php'" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprInclude _ IncRequire (ExprLit _ (LitString _ "file.php" _)) -> pure ()
                other -> assertFailure ("Expected ExprInclude IncRequire, got: " ++ show other)
              assertEqual "pretty printed" "require 'file.php'" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "require_once 'file.php'" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprInclude _ IncRequireOnce (ExprLit _ (LitString _ "file.php" _)) -> pure ()
                other -> assertFailure ("Expected ExprInclude IncRequireOnce, got: " ++ show other)
              assertEqual "pretty printed" "require_once 'file.php'" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "isset with trailing comma parses correctly" $ do
          case parseExpression "test.php" "isset($x, $y,)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprIsset _ [ExprVar _ (SimpleVar _ (VarName _ "x")), ExprVar _ (SimpleVar _ (VarName _ "y"))] -> pure ()
                other -> assertFailure ("Expected ExprIsset with 2 args, got: " ++ show other)
              assertEqual "pretty printed" "isset($x, $y)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "empty and eval with complex expressions" $ do
          case parseExpression "test.php" "empty($obj->prop)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprEmpty _ (ExprPropertyFetch _ (ExprVar _ (SimpleVar _ (VarName _ "obj"))) (MemberIdent (Ident _ "prop"))) -> pure ()
                other -> assertFailure ("Expected ExprEmpty on property fetch, got: " ++ show other)
              assertEqual "pretty printed" "empty($obj->prop)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "empty($arr['k'])" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprEmpty _ (ExprArrayAccess _ (ExprVar _ (SimpleVar _ (VarName _ "arr"))) (Just (ExprLit _ (LitString _ "k" _)))) -> pure ()
                other -> assertFailure ("Expected ExprEmpty on array access, got: " ++ show other)
              assertEqual "pretty printed" "empty($arr['k'])" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "include with concatenation and parentheses" $ do
          case parseExpression "test.php" "include $dir . '/file.php'" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprInclude _ IncInclude (ExprBinary _ OpConcat (ExprVar _ (SimpleVar _ (VarName _ "dir"))) (ExprLit _ (LitString _ "/file.php" _))) -> pure ()
                other -> assertFailure ("Expected ExprInclude with concat, got: " ++ show other)
              assertRoundTripExpr expr

          case parseExpression "test.php" "include('file.php')" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprInclude _ IncInclude (ExprLit _ (LitString _ "file.php" _)) -> pure ()
                other -> assertFailure ("Expected ExprInclude from parenthesized argument, got: " ++ show other)
              assertEqual "pretty printed" "include 'file.php'" (prettyPrintExpr expr)
              assertRoundTripExpr expr

      , testCase "language constructs are case-insensitive" $ do
          assertParsesOkExpr "ISSET($x)"
          assertParsesOkExpr "Empty($x)"
          assertParsesOkExpr "EVAL('$x = 1;')"
          assertParsesOkExpr "Include 'file.php'"
          assertParsesOkExpr "Require_Once 'file.php'"

      , testCase "language constructs in assignment and boolean context" $ do
          case parseExpression "test.php" "$res = include 'file.php'" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprAssign _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "res"))) (ExprInclude _ IncInclude (ExprLit _ (LitString _ "file.php" _))) -> pure ()
                other -> assertFailure ("Expected ExprAssign with ExprInclude, got: " ++ show other)
              assertRoundTripExpr expr

          case parseExpression "test.php" "!isset($x) && !empty($y)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprBinary _ OpBoolAnd (ExprUnary _ OpBoolNot (ExprIsset _ [_])) (ExprUnary _ OpBoolNot (ExprEmpty _ _)) -> pure ()
                other -> assertFailure ("Expected binary bool with isset and empty, got: " ++ show other)
              assertRoundTripExpr expr

      , testCase "print is an expression language construct (Issue #123)" $ do
          case parseExpression "test.php" "print 'hello'" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprPrint _ (ExprLit _ (LitString _ "hello" _)) -> pure ()
                other -> assertFailure ("Expected ExprPrint, got: " ++ show other)
              assertEqual "pretty printed" "print 'hello'" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "$x = print 1" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprAssign _ Nothing
                  (ExprVar _ (SimpleVar _ (VarName _ "x")))
                  (ExprPrint _ (ExprLit _ (LitInt _ 1 _))) -> pure ()
                other -> assertFailure ("Expected assignment with ExprPrint, got: " ++ show other)
              assertRoundTripExpr expr

          case parseExpression "test.php" "print 1 + 2" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprPrint _ (ExprBinary _ OpAdd _ _)) -> pure ()
            Right other -> assertFailure ("Expected print to contain the addition, got: " ++ show other)

          case parseExpression "test.php" "print $x and $ok" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprBinary _ OpLogicalAnd (ExprPrint _ _) _) -> pure ()
            Right other -> assertFailure ("Expected and to remain outside print, got: " ++ show other)

          case parseExpression "test.php" "print $x = 1" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprPrint _ (ExprAssign _ Nothing _ _)) -> pure ()
            Right other -> assertFailure ("Expected assignment inside print, got: " ++ show other)

          case parseExpression "test.php" "print print 1" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprPrint _ (ExprPrint _ _)) -> pure ()
            Right other -> assertFailure ("Expected right-associative print, got: " ++ show other)

          case parseProgram "test.php" "<?php print 'hello';" of
            Left err -> assertFailure (show (formatParseError err))
            Right (Program _ [StmtExpr _ (ExprPrint _ _)]) -> pure ()
            Right other -> assertFailure ("Expected print expression statement, got: " ++ show other)

      , testCase "the backtick execution operator is an expression (Issue #304)" $ do
          case parseProgram "issue304.php" "<?php echo `echo hi`;\n" of
            Left err -> assertFailure (show (formatParseError err))
            Right (Program _ [StmtEcho _ [ExprShellExec _ [StrLit "echo hi"]]]) -> pure ()
            Right other -> assertFailure ("Expected echo of a shell exec, got: " ++ show other)

          case parseExpression "issue304.php" "``" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              assertEqual "empty command" (ExprShellExec () []) (stripAnnotations expr)
              assertRoundTripExpr expr

          -- A backtick string decodes the escapes of a double-quoted one, with
          -- the backtick taking the place of the double quote: @\\`@ is a
          -- backtick, and @\\"@ keeps its backslash.
          case parseExpression "issue304.php" "`a\\`b\\\"c\\\\d\\$e\\n\"f`" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              assertEqual "decoded text" (ExprShellExec () [StrLit "a`b\\\"c\\d$e\n\"f"]) (stripAnnotations expr)
              assertRoundTripExpr expr

          case parseExpression "issue304.php" "`ls $dir {$opts['x']} ${name}`" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprShellExec _
                  [ StrLit "ls "
                  , StrExpr (ExprVar _ (SimpleVar _ (VarName _ "dir")))
                  , StrLit " "
                  , StrExpr (ExprArrayAccess _ _ _)
                  , StrLit " "
                  , StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name")))
                  ] -> pure ()
                other -> assertFailure ("Expected interpolated shell exec, got: " ++ show other)
              assertRoundTripExpr expr

          case parseExpression "issue304.php" "`a` . `b`" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprBinary _ OpConcat (ExprShellExec _ _) (ExprShellExec _ _)) -> pure ()
            Right other -> assertFailure ("Expected concatenation of shell execs, got: " ++ show other)

          case parseExpression "issue304.php" "`unterminated" of
            Left _ -> pure ()
            Right expr -> assertFailure ("Expected an unterminated backtick to be rejected, got: " ++ show expr)

      , testCase "exit and die are expression language constructs (Issue #124)" $ do
          let statusless =
                [ ("exit", ExitExit)
                , ("exit()", ExitExit)
                , ("die", ExitDie)
                , ("die()", ExitDie)
                ] :: [(Text, ExitKind)]
          forM_ statusless $ \(src, kind) ->
            case parseExpression "test.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right expr -> do
                case expr of
                  ExprExit _ k Nothing | k == kind -> pure ()
                  other -> assertFailure (show src ++ ": expected statusless " ++ show kind
                                          ++ ", got: " ++ show other)
                assertRoundTripExpr expr

          case parseExpression "test.php" "exit(0)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprExit _ ExitExit (Just (ExprLit _ (LitInt _ 0 _))) -> pure ()
                other -> assertFailure ("Expected exit with integer status, got: " ++ show other)
              assertEqual "pretty printed" "exit(0)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "die('err')" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprExit _ ExitDie (Just (ExprLit _ (LitString _ "err" _))) -> pure ()
                other -> assertFailure ("Expected die with string status, got: " ++ show other)
              assertEqual "pretty printed" "die('err')" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "$x = exit(1)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprAssign _ Nothing
                  (ExprVar _ (SimpleVar _ (VarName _ "x")))
                  (ExprExit _ ExitExit (Just (ExprLit _ (LitInt _ 1 _)))) -> pure ()
                other -> assertFailure ("Expected assignment with ExprExit, got: " ++ show other)
              assertRoundTripExpr expr

          case parseExpression "test.php" "$file or die('fail')" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprBinary _ OpLogicalOr (ExprVar _ _) (ExprExit _ ExitDie (Just _)) -> pure ()
                other -> assertFailure ("Expected or with die on the right, got: " ++ show other)
              assertRoundTripExpr expr

          case parseExpression "test.php" "exit($code . 'bye')" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprExit _ ExitExit (Just (ExprBinary _ OpConcat _ _))) -> pure ()
            Right other -> assertFailure ("Expected the concatenation as the status, got: " ++ show other)

          case parseExpression "test.php" "EXIT(2)" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprExit _ ExitExit (Just _)) -> pure ()
            Right other -> assertFailure ("Expected case-insensitive exit, got: " ++ show other)

          case parseExpression "test.php" "exit(...)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprCall _ (ExprExit _ ExitExit Nothing) FirstClassCallable -> pure ()
                other -> assertFailure ("Expected exit(...) ExprCall, got: " ++ show other)
              assertEqual "pretty printed" "exit(...)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          case parseExpression "test.php" "die(...)" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              case expr of
                ExprCall _ (ExprExit _ ExitDie Nothing) FirstClassCallable -> pure ()
                other -> assertFailure ("Expected die(...) ExprCall, got: " ++ show other)
              assertEqual "pretty printed" "die(...)" (prettyPrintExpr expr)
              assertRoundTripExpr expr

          forM_ (["<?php exit;", "<?php exit();", "<?php exit(0);", "<?php exit(\"msg\");"] :: [Text]) $ \src ->
            case parseProgram "test.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right (Program _ [StmtExpr _ (ExprExit _ ExitExit _)]) -> pure ()
              Right other -> assertFailure (show src ++ ": expected exit statement, got: " ++ show other)

          forM_ (["<?php die;", "<?php die();", "<?php die(1);", "<?php die(\"err\");"] :: [Text]) $ \src ->
            case parseProgram "test.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right (Program _ [StmtExpr _ (ExprExit _ ExitDie _)]) -> pure ()
              Right other -> assertFailure (show src ++ ": expected die statement, got: " ++ show other)

          case parseProgram "test.php" "<?php $obj->die(); $obj->exit();" of
            Left err -> assertFailure (show (formatParseError err))
            Right (Program _ [StmtExpr _ (ExprMethodCall {}), StmtExpr _ (ExprMethodCall {})]) -> pure ()
            Right other -> assertFailure ("Expected method calls named die and exit, got: " ++ show other)
      ]

  , testGroup "Double-quoted string escapes (Issue #87)"
      [ testCase "decode octal, hexadecimal, and unknown escapes" $ do
          let quoted body = "\"" <> body <> "\""
              cases =
                [ (quoted "\\q", "\\q")
                , (quoted "\\u", "\\u")
                , (quoted "\\101", "A")
                , (quoted "\\10", T.singleton (toEnum 8))
                , (quoted "\\0", T.singleton (toEnum 0))
                , (quoted "\\1011", "A1")
                , (quoted "\\377", T.singleton (toEnum 255))
                , (quoted "\\x41", "A")
                , (quoted "\\xFF", T.singleton (toEnum 255))
                , (quoted "\\x414", "A4")
                ]
          forM_ cases $ \(src, expected) ->
            case parseExpression "issue87.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right (ExprLit _ (LitString _ actual _)) ->
                assertEqual ("Unescaped value for " ++ show src) expected actual
              other -> assertFailure (show src ++ ": expected LitString, got " ++ show other)

      , testCase "known single-character escapes stay decoded" $ do
          let sourceBody = T.pack
                ['\\', 'n', '\\', 't', '\\', 'r', '\\', 'v', '\\', 'e'
                , '\\', 'f', '\\', '\\', '\\', '$', '\\', '"']
              expected = T.pack ['\n', '\t', '\r', '\v', '\ESC', '\f', '\\', '$', '"']
          case parseExpression "issue87.php" ("\"" <> sourceBody <> "\"") of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitString _ actual _)) ->
              assertEqual "known escape values" expected actual
            other -> assertFailure ("Expected LitString, got " ++ show other)

      , testCase "interpolated literal chunks use decoded escape values" $ do
          case parseExpression "issue87.php" "\"\\101 $name\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrLit "A ", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name")))])) -> pure ()
            other -> assertFailure ("Expected decoded interpolated string, got " ++ show other)

      , testCase "heredoc decodes escapes while nowdoc preserves them" $ do
          let body = "\\q \\101 \\x41 \\n"
              heredoc = "<<<EOF\n" <> body <> "\nEOF"
              nowdoc = "<<<'EOF'\n" <> body <> "\nEOF"
          case parseExpression "issue87.php" heredoc of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitHeredoc _ "EOF" content False _)) ->
              assertEqual "heredoc content" "\\q A A \n" content
            other -> assertFailure ("Expected heredoc, got " ++ show other)
          case parseExpression "issue87.php" nowdoc of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitHeredoc _ "EOF" content True _)) ->
              assertEqual "nowdoc content" body content
            other -> assertFailure ("Expected nowdoc, got " ++ show other)
      ]

  , testGroup "Braced Unicode string escapes (Issue #281)"
      [ testCase "rejects invalid braced Unicode escapes" $ do
          let cases =
                [ "\"\\u{}\""
                , "\"\\u{g}\""
                , "\"\\u{1g}\""
                , "\"\\u{1234567}\""
                , "\"\\u{110000}\""
                , "\"\\u{1\""
                ] :: [Text]
          forM_ cases $ \src ->
            case parseExpression "issue281.php" src of
              Left _ -> pure ()
              Right _ -> assertFailure ("Expected parse failure for: " ++ T.unpack src)

      , testCase "accepts valid braced Unicode escapes, including surrogates" $ do
          let cases =
                [ ("\"\\u{0}\"", T.singleton (toEnum 0))
                , ("\"\\u{000001}\"", T.singleton (toEnum 1))
                , ("\"\\u{2603}\"", T.singleton (toEnum 0x2603))
                , ("\"\\u{D800}\"", T.singleton (toEnum 0xD800))
                , ("\"\\u{10FFFF}\"", T.singleton (toEnum 0x10FFFF))
                ] :: [(Text, Text)]
          forM_ cases $ \(src, expected) ->
            case parseExpression "issue281.php" src of
              Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
              Right (ExprLit _ (LitString _ actual _)) ->
                assertEqual ("decoded value for " ++ T.unpack src) expected actual
              Right other -> assertFailure (T.unpack src ++ ": expected LitString, got: " ++ show other)

      , testCase "decodes valid braced Unicode escapes in interpolation and heredocs" $ do
          case parseExpression "issue281.php" "\"prefix \\u{2603} $name\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrLit literal, StrExpr _])) ->
              assertEqual "interpolated literal" ("prefix " <> T.singleton (toEnum 0x2603) <> " ") literal
            Right other -> assertFailure ("Expected interpolated string, got: " ++ show other)
          let heredoc = "<<<EOF\n\\u{2603} $name\nEOF"
          case parseExpression "issue281.php" heredoc of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitHeredocInterpolated _ "EOF" [StrLit literal, StrExpr _])) ->
              assertEqual "heredoc literal" (T.singleton (toEnum 0x2603) <> " ") literal
            Right other -> assertFailure ("Expected interpolated heredoc, got: " ++ show other)
      ]

  , testGroup "Double-quoted string interpolation (Issue #51)"
      [ testCase "simple variable interpolation parses into LitInterpolated" $ do
          case parseExpression "test.php" "\"hello $name\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ parts)) ->
              case parts of
                [StrLit "hello ", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name")))] -> pure ()
                _ -> assertFailure ("Unexpected string parts: " ++ show parts)
            other -> assertFailure ("Expected LitInterpolated, got: " ++ show other)

      , testCase "escaped dollar sign stays a plain literal string" $ do
          case parseExpression "test.php" "\"escaped \\$name\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitString _ "escaped $name" _)) -> pure ()
            other -> assertFailure ("Expected LitString, got: " ++ show other)

      , testCase "simple syntax property access and subscript become StrExpr parts" $ do
          case parseExpression "test.php" "\"$obj->a and $arr[0] and $arr[key] and $arr[$k]\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ parts)) -> do
              when (length parts /= 7) $
                assertFailure ("Expected 7 string parts, got: " ++ show parts)
              case parts of
                [ StrExpr (ExprPropertyFetch _ _ _)
                 , StrLit " and "
                 , StrExpr (ExprArrayAccess _ _ (Just (ExprLit _ (LitInt _ 0 _))))
                 , StrLit " and "
                 , StrExpr (ExprArrayAccess _ _ (Just (ExprLit _ (LitString _ "key" _))))
                 , StrLit " and "
                 , StrExpr (ExprArrayAccess _ _ (Just (ExprVar _ (SimpleVar _ (VarName _ "k")))))
                 ] -> pure ()
                _ -> assertFailure ("Unexpected string parts: " ++ show parts)
            other -> assertFailure ("Expected LitInterpolated, got: " ++ show other)

      , testCase "simple syntax subscript accepts a negative integer key (Issue #235)" $ do
          simple <- case parseExpression "test.php" "\"$a[-1]\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrExpr e@(ExprArrayAccess _ _ (Just key))])) -> do
              case key of
                ExprUnary _ OpUnaryMinus (ExprLit _ (LitInt _ 1 "1")) -> pure ()
                _ -> assertFailure ("Expected key -1, got: " ++ show key)
              pure e
            other -> assertFailure ("Expected one array access part, got: " ++ show other)
          braced <- case parseExpression "test.php" "\"{$a[-1]}\"" of
            Right (ExprLit _ (LitInterpolated _ [StrExpr e])) -> pure e
            other -> assertFailure ("Expected braced array access, got: " ++ show other)
          assertEqual "same AST as the braced form" (stripAnnotations braced) (stripAnnotations simple)

      , testCase "simple syntax subscript -0 is the string key \"-0\", as in PHP (Issue #235)" $
          case parseExpression "test.php" "\"$a[-0]\"" of
            Right (ExprLit _ (LitInterpolated _ [StrExpr (ExprArrayAccess _ _ (Just (ExprLit _ (LitString _ "-0" _))))])) -> pure ()
            other -> assertFailure ("Expected string key \"-0\", got: " ++ show other)

      , testCase "simple syntax subscript rejects a sign not followed by a number (Issue #235)" $
          forM_ [ "\"$a[+1]\"" :: Text
                , "\"$a[-x]\""
                , "\"$a[-$i]\""
                , "\"$a[-]\""
                ] $ \src ->
            case parseExpression "test.php" src of
              Left _ -> pure ()
              Right e -> assertFailure ("Expected " ++ show src ++ " to be rejected, got: " ++ show e)

      , testCase "complex curly syntax parses the full expression" $ do
          case parseExpression "test.php" "\"a{$arr['k']}b{$obj->b->c}c{ $name }d{notvar}e\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ parts)) ->
              case parts of
                [ StrLit "a"
                 , StrExpr (ExprArrayAccess _ _ (Just (ExprLit _ (LitString _ "k" _))))
                 , StrLit "b"
                 , StrExpr (ExprPropertyFetch _ (ExprPropertyFetch _ _ _) _)
                 , StrLit "c{ "
                 , StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name")))
                 , StrLit " }d{notvar}e"
                 ] -> pure ()
                _ -> assertFailure ("Unexpected string parts: " ++ show parts)
            other -> assertFailure ("Expected LitInterpolated, got: " ++ show other)

      , testCase "plain and stray-dollar strings remain LitString" $
          forM_ [ "\"plain\"" :: Text
                , "\"$\""
                , "\"$$\""
                , "\"$1abc\""
                , "\"{b}\""
                ] $ \src ->
            case parseExpression "test.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right (ExprLit _ (LitString _ _ _)) -> pure ()
              other -> assertFailure ("Expected LitString for " ++ show src ++ ", got: " ++ show other)

      , testCase "space after brace keeps it literal but the variable still interpolates" $
          case parseExpression "test.php" "\"a{ $name }b\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrLit "a{ ", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name"))), StrLit " }b"])) -> pure ()
            other -> assertFailure ("Expected literal brace around interpolation, got: " ++ show other)

      , testCase "dollar-dollar keeps the first dollar literal and interpolates the name" $
          case parseExpression "test.php" "\"$$name\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrLit "$", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name")))])) -> pure ()
            other -> assertFailure ("Expected literal $ plus interpolation, got: " ++ show other)

      , testCase "interpolated strings round-trip through pretty printing" $
          forM_ [ "\"hello $name\"" :: Text
                , "\"$obj->a and $arr[0]\""
                , "\"a{$arr['k']}b\""
                , "\"$a[-1] and $a[-0] and $a[-0x1F]\""
                ] $ \src -> do
            expr <- case parseExpression "test.php" src of
              Left err -> assertFailure (show (formatParseError err))
              Right e -> pure e
            reparsed <- case parseExpression "test.php" (prettyPrintExpr expr) of
              Left err -> assertFailure ("Reparse failed: " ++ show (formatParseError err))
              Right e -> pure e
            assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)
      ]

  , testGroup "Dollar-brace string interpolation (Issue #144)"
      [ testCase "dollar-brace variable interpolation parses into LitInterpolated" $ do
          case parseExpression "test.php" "\"${foo}\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrExpr (ExprVar _ (SimpleVar _ (VarName _ "foo")))])) -> pure ()
            other -> assertFailure ("Expected LitInterpolated, got: " ++ show other)

      , testCase "allVariables reports the dollar-brace interpolated name" $ do
          case parseExpression "test.php" "\"${foo}\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> assertEqual "variables" ["foo"] (allVariables expr)

      , testCase "mixed dollar-brace strings keep surrounding literal chunks" $ do
          case parseExpression "test.php" "\"hello ${name}!\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrLit "hello ", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name"))), StrLit "!"])) -> pure ()
            other -> assertFailure ("Expected mixed LitInterpolated parts, got: " ++ show other)

      , testCase "dollar-brace interpolations round-trip through pretty printing" $
          forM_ [ "\"${foo}\"" :: Text
                , "\"hello ${name}!\""
                , "\"${a} and $b and {$c}\""
                ] $ \src -> do
            expr <- case parseExpression "test.php" src of
              Left err -> assertFailure (show (formatParseError err))
              Right e@(ExprLit _ (LitInterpolated _ _)) -> pure e
              Right other -> assertFailure ("Expected LitInterpolated, got: " ++ show other)
            assertRoundTripExpr expr
      ]

  , testGroup "Escaped dollar printing (Issue #88)"
      [ testCase "literal dollars and backslashes in text parts survive printing" $
          forM_
            [ "\"literal \\$name $other\"" :: Text
            , "\"\\$name $a\""
            , "\"\\${x} $a\""
            , "\"\\\\$name $a\""
            ] $ \src ->
            case parseExpression "issue88.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right expr -> assertRoundTripExpr expr

      , testCase "escaped dollars reprint escaped, safe dollars stay bare" $ do
          let printedFor src = do
                expr <- case parseExpression "issue88.php" src of
                  Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
                  Right e -> pure e
                pure (prettyPrintExpr expr)
          escaped <- printedFor (T.pack "\"literal \\$name $other\"")
          assertEqual "literal $name reprints as \\$name"
            (T.pack "\"literal \\$name {$other}\"") escaped
          safe <- printedFor (T.pack "\"a\\$ $a\"")
          assertEqual "a $ before a space needs no escape"
            (T.pack "\"a$ {$a}\"") safe
          dollarBrace <- printedFor (T.pack "\"\\${x} $a\"")
          assertEqual "literal ${x} reprints as \\${x}"
            (T.pack "\"\\${x} {$a}\"") dollarBrace
      ]

  , testGroup "Escaped double quotes in interpolated strings (Issue #111)"
      [ testCase "escaped double quotes in interpolated text survive printing and round-trip (minimal)" $ do
          let src = "\"\\\"$x\"" :: Text
          case parseExpression "issue111.php" src of
            Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
            Right expr -> assertRoundTripExpr expr
      , testCase "escaped double quotes reprint escaped (minimal)" $ do
          case parseExpression "issue111.php" "\"\\\"$x\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr ->
              assertEqual "escaped double quotes reprint as \\\""
                "\"\\\"{$x}\"" (prettyPrintExpr expr)
      , testCase "user reported reproducer round-trips" $ do
          let src = "\"hello \\\"world\\\" $x\"" :: Text
          case parseExpression "issue111.php" src of
            Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
            Right expr -> assertRoundTripExpr expr
      , testCase "user reported reproducer reprints escaped" $ do
          case parseExpression "issue111.php" "\"hello \\\"world\\\" $x\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr ->
              assertEqual "escaped double quotes reprint as \\\""
                "\"hello \\\"world\\\" {$x}\"" (prettyPrintExpr expr)
      , testCase "interpolated strings with combinations of escaped double quotes, dollars, and backslashes" $ do
          forM_
            [ "\"hello \\\"world\\\" \\$name \\\\ $x\"" :: Text
            , "\"\\\"\\\\\\\" \\$x $y\""
            , "\"\\\\\\\"$x\""
            , "\"\\\"$x\\\"\""
            , "\"a \\\" b \\$c \\\\ d $e\""
            ] $ \src ->
            case parseExpression "issue111.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right expr -> assertRoundTripExpr expr
      ]

  , testGroup "List destructuring syntax (Issue #125)"
      [ testCase "basic list assignment" $ do
          assertParsesOkExpr "list($a, $b) = $arr"
          case parseExpression "test.php" "list($a, $b) = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprList _ [ArrayItem _ Nothing (ExprVar _ _) False False, ArrayItem _ Nothing (ExprVar _ _) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "keyed items" $ do
          assertParsesOkExpr "list(\"k\" => $v) = $arr"
          case parseExpression "test.php" "list(\"k\" => $v) = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprList _ [ArrayItem _ (Just (ExprLit _ (LitString _ "k" _))) (ExprVar _ _) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "nested list" $ do
          assertParsesOkExpr "list($a, list($b, $c)) = $arr"
          case parseExpression "test.php" "list($a, list($b, $c)) = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprList _ [ArrayItem _ Nothing (ExprVar _ _) False False, ArrayItem _ Nothing (ExprList _ [_, _]) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "omitted slots" $ do
          assertParsesOkExpr "list($a, , $b) = $arr"
          case parseExpression "test.php" "list($a, , $b) = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprList _ [ArrayItem _ Nothing (ExprVar _ _) False False, ArrayItemEmpty _, ArrayItem _ Nothing (ExprVar _ _) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "multiple and leading omitted slots" $ do
          assertParsesOkExpr "list(, $b) = $arr"
          assertParsesOkExpr "list(, , $c) = $arr"
          assertParsesOkExpr "list($a, , , $b) = $arr"
          case parseExpression "test.php" "list(, , $c) = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprList _ [ArrayItemEmpty _, ArrayItemEmpty _, ArrayItem _ Nothing (ExprVar _ _) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "trailing commas" $ do
          assertParsesOkExpr "list($a, $b,) = $arr"
          assertParsesOkExpr "list($a, ,) = $arr"
          case parseExpression "test.php" "list($a, $b,) = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprList _ [ArrayItem _ Nothing (ExprVar _ _) False False, ArrayItem _ Nothing (ExprVar _ _) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "case insensitivity" $ do
          assertParsesOkExpr "LIST($a, $b) = $arr"
          assertParsesOkExpr "List($a, $b) = $arr"
      ]
  , testGroup "Array destructuring with omitted elements (Issue #126)"
      [ testCase "basic array destructuring with omitted elements" $ do
          assertParsesOkExpr "[$a, , $b] = $arr"
          case parseExpression "test.php" "[$a, , $b] = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprArray _ [ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "a"))) False False, ArrayItemEmpty _, ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "b"))) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "leading omitted elements" $ do
          assertParsesOkExpr "[, $b] = $arr"
          assertParsesOkExpr "[, , $c] = $arr"
          case parseExpression "test.php" "[, , $c] = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprArray _ [ArrayItemEmpty _, ArrayItemEmpty _, ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "c"))) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "multiple and trailing omitted slots" $ do
          assertParsesOkExpr "[$a, , , $b] = $arr"
          assertParsesOkExpr "[$a, ,] = $arr"
          case parseExpression "test.php" "[$a, ,] = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprArray _ [ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "a"))) False False, ArrayItemEmpty _]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "keyed items with omitted slots" $ do
          assertParsesOkExpr "[\"k\" => $v, , \"x\" => $y] = $arr"
          case parseExpression "test.php" "[\"k\" => $v, , \"x\" => $y] = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprArray _ [ArrayItem _ (Just (ExprLit _ (LitString _ "k" _))) (ExprVar _ _) False False, ArrayItemEmpty _, ArrayItem _ (Just (ExprLit _ (LitString _ "x" _))) (ExprVar _ _) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      , testCase "nested array destructuring with omitted elements" $ do
          assertParsesOkExpr "[$a, [$b, , $c]] = $arr"
          case parseExpression "test.php" "[$a, [$b, , $c]] = $arr" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing (ExprArray _ [ArrayItem _ Nothing (ExprVar _ _) False False, ArrayItem _ Nothing (ExprArray _ [ArrayItem _ Nothing (ExprVar _ _) False False, ArrayItemEmpty _, ArrayItem _ Nothing (ExprVar _ _) False False]) False False]) _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      ]

  , testGroup "Assignment targets (Issue #283)"
      [ testCase "rejects the reported non-assignable expression" $ do
          case parseProgram "issue283.php" "<?php $a3.0 = 1;" of
            Left _ -> pure ()
            Right program ->
              assertFailure ("Expected a parse error, got: " ++ show program)

      , testCase "rejects non-assignable value-assignment targets" $ do
          forM_ [ "1 = $a"
                , "'text' = $a"
                , "($a + $b) = $c"
                , "foo() = $a"
                , "($a ? $b : $c) = $d"
                , "$obj?->prop = 1"
                , "1 += $a"
                , "($a + $b) .= $c"
                , "[1, $b] = $arr"
                , "[$a, foo()] = $arr"
                , "[...$a] = $arr"
                , "list($a, 1) = $arr"
                , "[$a] += $arr"
                , "($a + $b)[0] = 1"
                , "($a + $b)->prop = 1"
                , "$obj?->prop[0] = 1"
                ] $ \src ->
            case parseExpression "issue283.php" src of
              Left _ -> pure ()
              Right expr ->
                assertFailure (T.unpack src ++ ": expected a parse error, got: " ++ show expr)

      , testCase "rejects non-assignable by-reference targets" $ do
          forM_ [ "1 =& $a"
                , "foo() =& $a"
                , "($a + $b) =& $c"
                , "($a ? $b : $c) =& $d"
                , "[$a] =& $arr"
                ] $ \src ->
            case parseExpression "issue283.php" src of
              Left _ -> pure ()
              Right expr ->
                assertFailure (T.unpack src ++ ": expected a parse error, got: " ++ show expr)

      , testCase "keeps valid assignment targets accepted" $ do
          forM_ [ "$a = 1"
                , "$arr[] = 1"
                , "$arr[0] += 1"
                , "$obj->prop = 1"
                , "Klass::$prop = 1"
                , "foo()[0] = 1"
                , "foo()->prop = 1"
                , "[$a, [$b, $c]] = $arr"
                , "list($obj->prop, $arr[0]) = $arr"
                ] assertParsesOkExpr
      ]

  , testGroup "Nullsafe chains in write contexts (Issue #326)"
      [ testCase "rejects the reported programs" $ do
          forM_ [ "unset($a?->b);"
                , "$x = &$a?->b;"
                , "$a?->b++;"
                , "++$a?->b;"
                ] $ \stmt -> assertRejectsProgram ("<?php " <> stmt)

      , testCase "rejects nullsafe chains anywhere in a write target" $ do
          forM_ [ "unset($a?->b->c);"
                , "unset($a?->b[0]);"
                , "unset($a[0]?->b);"
                , "unset($a?->b::$c);"
                , "unset($a?->m());"
                , "$x = &$a?->b->c;"
                , "$x = &$a?->b[0];"
                , "$x = &$a?->m();"
                , "$x = &$a?->m()->c;"
                , "$x = &$a->m()?->b;"
                , "$x = &$a?->b::$c;"
                , "$x = &$a?->b::m();"
                , "$x = &$a?->b::m()->c;"
                , "$a?->b::m()->c = 1;"
                , "$a?->b--;"
                , "--$a?->b;"
                , "$a?->b->c++;"
                , "++$a?->b->c;"
                , "$a?->b[0]++;"
                , "++$a?->b[0];"
                , "$a?->m()->c++;"
                , "$a?->b::$c++;"
                , "$y = [&$a?->b];"
                , "$y = [$k => &$a?->b];"
                , "foreach ($x as $a?->b) {}"
                , "foreach ($x as &$a?->b) {}"
                , "foreach ($x as $k => $a?->b) {}"
                , "foreach ($x as $a?->b => $v) {}"
                , "foreach ($x as [$a?->b]) {}"
                ] $ \stmt -> assertRejectsProgram ("<?php " <> stmt)

      , testCase "rejects other non-writable increment, unset and reference targets" $ do
          forM_ [ "1++;"
                , "foo()++;"
                , "unset(foo());"
                , "$y = [&foo()];"
                , "foreach ($x as foo()) {}"
                , "foreach ($x as &[$a]) {}"
                , "foreach ($x as [$a] => $b) {}"
                ] $ \stmt -> assertRejectsProgram ("<?php " <> stmt)

      , testCase "keeps nullsafe reads and non-nullsafe write targets accepted" $ do
          forM_ [ "unset($a->b, $a[0], A::$b, A::$b[0], $a::$b, foo()->b);"
                , "$x = &$a->b;"
                , "$x = &$a->m();"
                , "$x = &A::$b;"
                , "$x = &$a?->b()();"
                , "$a->b++;"
                , "++$a->b;"
                , "foo()[0]++;"
                , "$a::$b++;"
                , "$y = [&$a->b, $k => &$a[0]];"
                , "$x = $a?->b;"
                , "$a->m()?->b;"
                , "isset($a?->b);"
                , "$f = $a?->b::m(...);"
                , "foreach ($x as &$a->b) {}"
                , "foreach ($x as $k => [$a, $b]) {}"
                , "foreach ($x as $a[0] => &$b) {}"
                , "foreach ($x as [&$a, $b]) {}"
                ] $ \stmt ->
            case parseProgram "issue326.php" ("<?php " <> stmt) of
              Left err -> assertFailure (T.unpack stmt ++ ": " ++ show (formatParseError err))
              Right _ -> pure ()
      ]

  , testGroup "By-reference assignment (Issue #138)"
      [ testCase "$a =& $b parses as a by-reference assignment" $ do
          case parseExpression "test.php" "$a =& $b" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssignRef _ (ExprVar _ (SimpleVar _ (VarName _ "a"))) (ExprVar _ (SimpleVar _ (VarName _ "b")))) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)

      , testCase "$a = &$b is the same production as $a =& $b" $ do
          let spellings = ["$a =& $b", "$a = &$b", "$a = & $b", "$a=&$b"]
          forM_ spellings $ \src ->
            case parseExpression "test.php" src of
              Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
              Right expr ->
                assertEqual (T.unpack src ++ ": AST") (stripAnnotations refAB) (stripAnnotations expr)

      , testCase "By-reference assignment accepts every variable-like target" $ do
          forM_ [ "$a =& foo()"
                , "$a =& $arr[0]"
                , "$a =& $obj->prop"
                , "$a =& $obj->method()"
                , "$a =& Klass::$prop"
                , "$a =& Klass::make()"
                , "$a =& $$name"
                , "$arr['k'] =& $b"
                , "$obj->prop =& $b"
                ] assertParsesOkExpr

      , testCase "By-reference assignment rejects non-variable sources" $ do
          forM_ [ "$a =& new Foo()"
                , "$a =& 1"
                , "$a =& 'text'"
                , "$a =& $b + 1"
                , "$a =& [1, 2]"
                ] $ \src ->
            case parseExpression "test.php" src of
              Left _ -> pure ()
              Right expr -> assertFailure (T.unpack src ++ ": expected a parse error, got: " ++ show expr)

      , testCase "By-reference assignment is right-nested inside a statement" $ do
          case parseProgram "test.php" "<?php $a =& $b;" of
            Left err -> assertFailure (show (formatParseError err))
            Right (Program _ [StmtExpr _ (ExprAssignRef _ (ExprVar _ (SimpleVar _ (VarName _ "a"))) (ExprVar _ (SimpleVar _ (VarName _ "b"))))]) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)

      , testCase "Value assignments are unaffected" $ do
          forM_ ["$a = $b", "$a += 1", "$a &= $b", "$a = $b & $c", "$a = $b && $c"] assertParsesOkExpr
          case parseExpression "test.php" "$a = $b" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprAssign _ Nothing _ _) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)
      ]

  , testGroup "Compound assignment with **=, <<=, >>= (Issue #237)"
      [ testCase (T.unpack src) $ case parseExpression "test.php" src of
          Left err -> assertFailure (show (formatParseError err))
          Right (ExprAssign _ op _ _) -> op @?= Just expected
          other -> assertFailure ("Unexpected AST: " ++ show other)
      | (src, expected) <-
          [ ("$a **= 2", OpPow), ("$a <<= 2", OpShiftLeft), ("$a >>= 2", OpShiftRight) ]
      ]

  , testGroup "By-reference array items (Issue #139)"
      [ testCase "Square bracket array with by-reference item parses with itemByRef = True" $ do
          assertParsesOkExpr "[&$a]"
          case parseExpression "test.php" "[&$a]" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprArray _ [ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "a"))) False True]) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)

      , testCase "array() construct with by-reference item parses with itemByRef = True" $ do
          assertParsesOkExpr "array(&$a)"
          case parseExpression "test.php" "array(&$a)" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprArray _ [ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "a"))) False True]) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)

      , testCase "Mixed array with value and by-reference items parses correctly" $ do
          assertParsesOkExpr "[$x, &$y]"
          case parseExpression "test.php" "[$x, &$y]" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprArray _ [ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "x"))) False False, ArrayItem _ Nothing (ExprVar _ (SimpleVar _ (VarName _ "y"))) False True]) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)

      , testCase "Keyed array item with by-reference value parses correctly" $ do
          assertParsesOkExpr "['key' => &$val]"
          case parseExpression "test.php" "['key' => &$val]" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprArray _ [ArrayItem _ (Just (ExprLit _ (LitString _ "key" _))) (ExprVar _ (SimpleVar _ (VarName _ "val"))) False True]) -> pure ()
            other -> assertFailure ("Unexpected AST: " ++ show other)

      , testCase "Program with by-reference array items parses successfully" $ do
          case parseProgram "test.php" "<?php [&$a]; array(&$a);" of
            Left err -> assertFailure (show (formatParseError err))
            Right _ -> pure ()

      , testCase "Pretty printing by-reference array items" $ do
          case parseExpression "test.php" "[&$a, 'k' => &$b]" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              let printed = prettyPrintExpr expr
              assertEqual "pretty-printed representation" "[&$a, 'k' => &$b]" printed
              case parseExpression "test.php" printed of
                Left err2 -> assertFailure ("Failed to re-parse: " ++ show (formatParseError err2))
                Right reparsed ->
                  assertEqual "round-trip AST equality" (stripAnnotations expr) (stripAnnotations reparsed)

      , testCase "Reject by-reference array keys" $ do
          forM_ [ "[&$a => $b]"
                , "array(&$a => $b)"
                , "[&$a => &$b]"
                , "array(&$a => &$b)"
                , "[...&$a]"
                ] $ \src ->
            case parseExpression "test.php" src of
              Left _ -> pure ()
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)
      ]

  , testGroup "Binary string prefix (Issue #143)"
      [ testCase "prefixed single- and double-quoted strings are plain string literals" $ do
          forM_ [ "b'hello'" :: Text, "B'hello'", "b\"hello\"", "B\"hello\"" ] $ \src ->
            case parseExpression "issue143.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right (ExprLit _ (LitString _ "hello" raw)) ->
                assertEqual ("raw text for " ++ show src) src raw
              other -> assertFailure (show src ++ ": expected LitString, got " ++ show other)

      , testCase "prefixed double-quoted strings still interpolate and decode escapes" $ do
          case parseExpression "issue143.php" "b\"hi $name\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitInterpolated _ [StrLit "hi ", StrExpr (ExprVar _ (SimpleVar _ (VarName _ "name")))])) -> pure ()
            other -> assertFailure ("Expected LitInterpolated, got " ++ show other)
          case parseExpression "issue143.php" "B\"\\101\"" of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitString _ "A" _)) -> pure ()
            other -> assertFailure ("Expected decoded LitString, got " ++ show other)

      , testCase "prefixed strings round-trip through the pretty printer" $
          forM_ [ "b'hello'" :: Text, "B\"hi $name\"", "b\"hello\" . B'world'" ] $ \src ->
            case parseExpression "issue143.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right expr -> assertRoundTripExpr expr

      , testCase "a bare b stays an identifier and a detached prefix is rejected" $ do
          assertParsesOkExpr "b"
          assertParsesOkExpr "$b . b"
          forM_ [ "ab'hello'" :: Text, "b 'hello'" ] $ \src ->
            case parseExpression "issue143.php" src of
              Left _ -> pure ()
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)
      ]

  , testGroup "Binary heredoc and nowdoc prefix (Issue #186)"
      [ testCase "binary-prefixed heredocs and nowdocs parse as LitHeredoc" $ do
          forM_ [ "b<<<EOT\nhello\nEOT\n" :: Text
                , "B<<<EOT\nhello\nEOT\n"
                , "b<<<'EOT'\nhello\nEOT\n"
                , "B<<<'EOT'\nhello\nEOT\n"
                , "b<<<\"EOT\"\nhello\nEOT\n"
                , "B<<<\"EOT\"\nhello\nEOT\n"
                ] $ \src ->
            case parseExpression "issue186.php" src of
              Left err -> assertFailure (show src ++ ": " ++ show (formatParseError err))
              Right (ExprLit _ (LitHeredoc _ "EOT" "hello" isNowdoc _)) ->
                if "EOT'" `T.isInfixOf` src
                  then assertBool "expected nowdoc" isNowdoc
                  else assertBool "expected heredoc" (not isNowdoc)
              other -> assertFailure (show src ++ ": expected LitHeredoc, got " ++ show other)

      , testCase "binary-prefixed heredoc inside full program parses successfully" $ do
          case parseProgram "issue186.php" "<?php\n$a = b<<<EOT\nhello\nEOT;\n" of
            Left err -> assertFailure (show (formatParseError err))
            Right _ -> pure ()
          case parseProgram "issue186.php" "<?php\n$a = b<<<'EOT'\nhello\nEOT;\n" of
            Left err -> assertFailure (show (formatParseError err))
            Right _ -> pure ()
          case parseProgram "issue186.php" "<?php\n$a = B<<<EOT\nhello\nEOT;\n" of
            Left err -> assertFailure (show (formatParseError err))
            Right _ -> pure ()

      , testCase "binary-prefixed flexible indented heredoc strips indentation correctly" $ do
          let src = "b<<<EOT\n    hello\n    world\n    EOT\n" :: Text
          case parseExpression "issue186.php" src of
            Left err -> assertFailure (show (formatParseError err))
            Right (ExprLit _ (LitHeredoc _ "EOT" "hello\nworld" False _)) -> pure ()
            other -> assertFailure ("expected indented LitHeredoc, got: " ++ show other)

      , testCase "a bare b stays an identifier and a detached prefix is rejected" $ do
          assertParsesOkExpr "b"
          assertParsesOkExpr "$b . b"
          forM_ [ "ab<<<EOT\nhello\nEOT\n" :: Text
                , "b <<<EOT\nhello\nEOT\n"
                , "B <<<EOT\nhello\nEOT\n"
                ] $ \src ->
            case parseExpression "issue186.php" src of
              Left _ -> pure ()
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)
      ]

  , testGroup "Heredoc closer indented deeper than its body (Issue #240)"
      [ testCase "a body line shallower than the closer is rejected, naming the level" $ do
          forM_ [ ("<?php echo <<<EOT\nvalue\n  EOT;\n" :: Text, "issue240.php:2:1: error: Invalid body indentation level (expecting an indentation level of at least 2)")
                , ("<?php echo <<<'EOT'\nvalue\n  EOT;\n", "issue240.php:2:1: error: Invalid body indentation level (expecting an indentation level of at least 2)")
                , ("<?php $x = 1; echo <<<EOT\nv$x\n  EOT;\n", "issue240.php:2:1: error: Invalid body indentation level (expecting an indentation level of at least 2)")
                , ("<?php echo <<<EOT\n    a\n  b\n    EOT;\n", "issue240.php:3:1: error: Invalid body indentation level (expecting an indentation level of at least 4)")
                ] $ \(src, expected) ->
            case parseProgram "issue240.php" src of
              Left err -> assertEqual (T.unpack src) expected (formatParseError err)
              Right prog -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show prog)

      , testCase "a closer no deeper than the body still parses, blank lines exempt" $ do
          forM_ [ ("<?php echo <<<EOT\n    value\n  EOT;\n" :: Text, "  value")
                , ("<?php echo <<<EOT\n  value\n  EOT;\n", "value")
                , ("<?php echo <<<EOT\nvalue\nEOT;\n", "value")
                , ("<?php echo <<<EOT\n  a\n\n  b\n  EOT;\n", "a\n\nb")
                , ("<?php echo <<<EOT\n  a\n \n  b\n  EOT;\n", "a\n\nb")
                ] $ \(src, content) ->
            case parseProgram "issue240.php" src of
              Right (Program _ [StmtEcho _ [ExprLit _ (LitHeredoc _ "EOT" c False _)]]) ->
                assertEqual (T.unpack src) content c
              other -> assertFailure (T.unpack src ++ ": expected a heredoc, got: " ++ show other)
      ]

  , testGroup "Heredoc body indentation of a different kind from the closer (Issue #262)"
      [ testCase "a body line indented with the other whitespace character is rejected" $ do
          forM_ [ ("<?php echo <<<EOT\n  value\n\tEOT;\n" :: Text, "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<EOT\n\tvalue\n  EOT;\n", "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<'EOT'\n  value\n\tEOT;\n", "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php $x = 1; echo <<<EOT\n  v$x\n\tEOT;\n", "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<EOT\n\ta\n  b\n\tEOT;\n", "issue262.php:3:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<EOT\n\tx\n    EOT;\n", "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<EOT\n  a\n\t\n  b\n  EOT;\n", "issue262.php:3:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                ] $ \(src, expected) ->
            case parseProgram "issue262.php" src of
              Left err -> assertEqual (T.unpack src) expected (formatParseError err)
              Right prog -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show prog)

      , testCase "a closer whose own indentation mixes both characters is rejected" $ do
          forM_ [ ("<?php echo <<<EOT\n \tvalue\n \tEOT;\n" :: Text, "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<EOT\n\t value\n\t EOT;\n", "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<EOT\n \tEOT;\n", "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                , ("<?php echo <<<EOT\n\n \tEOT;\n", "issue262.php:2:1: error: Invalid indentation - tabs and spaces cannot be mixed")
                ] $ \(src, expected) ->
            case parseProgram "issue262.php" src of
              Left err -> assertEqual (T.unpack src) expected (formatParseError err)
              Right prog -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show prog)

      , testCase "indentation agreeing with the closer still parses, past the stripped prefix too" $ do
          forM_ [ ("<?php echo <<<EOT\n\tvalue\n\tEOT;\n" :: Text, "value")
                , ("<?php echo <<<EOT\n\t value\n\tEOT;\n", " value")
                , ("<?php echo <<<EOT\n   \tx\n  EOT;\n", " \tx")
                , ("<?php echo <<<EOT\n \tx\nEOT;\n", " \tx")
                , ("<?php echo <<<EOT\n\t\ta\n\t\n\t\tb\n\tEOT;\n", "\ta\n\n\tb")
                ] $ \(src, content) ->
            case parseProgram "issue262.php" src of
              Right (Program _ [StmtEcho _ [ExprLit _ (LitHeredoc _ "EOT" c False _)]]) ->
                assertEqual (T.unpack src) content c
              other -> assertFailure (T.unpack src ++ ": expected a heredoc, got: " ++ show other)
      ]

  , testGroup "Nullsafe operator with first-class callables rejection (Issue #187)"
      [ testCase "nullsafe method call with first-class callable is rejected" $ do
          forM_ [ "$obj?->method(...)" :: Text
                , "$obj?->$method(...)"
                , "$obj?->{\"method\"}(...)"
                , "$a?->b()?->c(...)"
                , "$a?->b->c(...)"
                , "$a?->b()->c(...)"
                , "$a?->arr[0]->c(...)"
                , "($a?->b)->c(...)"
                ] $ \src ->
            case parseExpression "issue187.php" src of
              Left err ->
                assertEqual (T.unpack src ++ ": expected specific error message")
                  (Just "Cannot combine nullsafe operator with Closure creation")
                  (errorCustom err)
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)

      , testCase "nullsafe first-class callable inside program is rejected" $ do
          case parseProgram "issue187.php" "<?php\n$f = $obj?->method(...);\n" of
            Left err ->
              assertEqual "expected specific error message for program"
                (Just "Cannot combine nullsafe operator with Closure creation")
                (errorCustom err)
            Right prog -> assertFailure ("expected parse error for program, got: " ++ show prog)

      , testCase "valid first-class callables and nullsafe calls continue to be accepted" $ do
          assertParsesOkExpr "$obj?->method()"
          assertParsesOkExpr "$obj->method(...)"
          assertParsesOkExpr "Foo::method(...)"
          assertParsesOkExpr "strlen(...)"
          assertParsesOkExpr "$a?->b->c()"
          assertParsesOkExpr "$a->b->c(...)"
          assertParsesOkExpr "($obj?->fn)(...)"
      ]

  , testGroup "Positional arguments after argument unpacking rejection (Issue #190)"
      [ testCase "positional arguments after unpacking are rejected in function, method, and constructor calls" $ do
          forM_ [ "foo($a, ...$args, $b)" :: Text
                , "foo(...$args, $b)"
                , "foo(...$args, $b, $c)"
                , "foo($a, ...$args, name: $b, $c)"
                , "$obj->method(...$args, $b)"
                , "$obj?->method(...$args, $b)"
                , "Foo::bar(...$args, $b)"
                , "$fn(...$args, $b)"
                , "new Foo(...$args, $b)"
                , "new class(...$args, $b) {}"
                ] $ \src ->
            case parseExpression "issue190.php" src of
              Left err ->
                assertEqual (T.unpack src ++ ": expected specific error message")
                  (Just "Cannot use positional argument after argument unpacking")
                  (errorCustom err)
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)

      , testCase "positional argument after unpacking inside program is rejected" $ do
          case parseProgram "issue190.php" "<?php foo($a, ...$args, $b);" of
            Left err ->
              assertEqual "expected specific error message for program"
                (Just "Cannot use positional argument after argument unpacking")
                (errorCustom err)
            Right prog -> assertFailure ("expected parse error for program, got: " ++ show prog)

      , testCase "valid unpacking and named arguments continue to be accepted" $ do
          assertParsesOkExpr "foo(...$args)"
          assertParsesOkExpr "foo($a, $b, ...$args)"
          assertParsesOkExpr "foo($a, ...$args, name: $b)"
          assertParsesOkExpr "foo(...$a, ...$b)"
          assertParsesOkExpr "foo(...$a, b: $b, c: $c)"
          assertParsesOkExpr "$obj->method(...$args)"
          assertParsesOkExpr "Foo::bar(...$args)"
          assertParsesOkExpr "new Foo(...$args)"
          assertParsesOkExpr "new Foo($a, ...$args)"
          assertParsesOkExpr "new Foo(...$args, name: $b)"
          assertParsesOkExpr "new class(...$args) {}"
          assertParsesOkExpr "new class(...$args, name: $b) {}"
      ]

  , testGroup "Positional arguments after named arguments rejection (Issue #202)"
      [ testCase "positional arguments after named arguments are rejected in function, method, and constructor calls" $ do
          forM_ [ "foo(a: 1, $b)" :: Text
                , "foo($a, b: 1, $c)"
                , "$obj->bar(a: 1, $b)"
                , "$obj?->bar(a: 1, $b)"
                , "Foo::bar(a: 1, $b)"
                , "$fn(a: 1, $b)"
                , "new Foo(a: 1, $b)"
                , "new class(a: 1, $b) {}"
                ] $ \src ->
            case parseExpression "issue202.php" src of
              Left err ->
                assertEqual (T.unpack src ++ ": expected specific error message")
                  (Just "Cannot use positional argument after named argument")
                  (errorCustom err)
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)

      , testCase "positional argument after named argument inside program is rejected" $ do
          case parseProgram "issue202.php" "<?php foo(a: 1, $b);" of
            Left err ->
              assertEqual "expected specific error message for program"
                (Just "Cannot use positional argument after named argument")
                (errorCustom err)
            Right prog -> assertFailure ("expected parse error for program, got: " ++ show prog)

      , testCase "valid named and positional argument orderings continue to be accepted" $ do
          assertParsesOkExpr "foo($b, a: 1)"
          assertParsesOkExpr "foo(1, 2)"
          assertParsesOkExpr "foo(a: 1, b: 2)"
          assertParsesOkExpr "foo(...$args, a: 1)"
          assertParsesOkExpr "$obj->bar($b, a: 1)"
          assertParsesOkExpr "new Foo($b, a: 1)"
          assertParsesOkExpr "new class($b, a: 1) {}"
      ]

  , testGroup "Empty array and list destructuring rejection (Issue #206)"
      [ testCase "empty array destructuring assignment is rejected" $ do
          forM_ [ "[] = $arr" :: Text
                , "[,] = $arr"
                , "[,,] = $arr"
                , "[[]] = $arr"
                , "[$a, []] = $arr"
                , "[\"k\" => []] = $arr"
                , "[$a, [,,]] = $arr"
                ] $ \src ->
            case parseExpression "issue206.php" src of
              Left err ->
                assertEqual (T.unpack src ++ ": expected specific error message")
                  (Just "Cannot use empty list")
                  (errorCustom err)
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)

      , testCase "empty list destructuring assignment is rejected" $ do
          forM_ [ "list() = $arr" :: Text
                , "list(,) = $arr"
                , "list(,,) = $arr"
                , "list(list()) = $arr"
                , "list($a, list()) = $arr"
                , "list(\"k\" => list()) = $arr"
                , "list($a, list(,)) = $arr"
                ] $ \src ->
            case parseExpression "issue206.php" src of
              Left err ->
                assertEqual (T.unpack src ++ ": expected specific error message")
                  (Just "Cannot use empty list")
                  (errorCustom err)
              Right expr -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show expr)

      , testCase "empty destructuring in programs is rejected" $ do
          forM_ [ "<?php [] = $arr;" :: Text
                , "<?php list() = $arr;"
                , "<?php [[]] = $arr;"
                , "<?php list(list()) = $arr;"
                ] $ \src ->
            case parseProgram "issue206.php" src of
              Left err ->
                assertEqual (T.unpack src ++ ": expected specific error message")
                  (Just "Cannot use empty list")
                  (errorCustom err)
              Right prog -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show prog)

      , testCase "empty destructuring in foreach is rejected" $ do
          forM_ [ "<?php foreach ($arr as []) {}" :: Text
                , "<?php foreach ($arr as list()) {}"
                , "<?php foreach ($arr as $k => []) {}"
                , "<?php foreach ($arr as $k => list()) {}"
                , "<?php foreach ($arr as [$a, []]) {}"
                ] $ \src ->
            case parseProgram "issue206.php" src of
              Left err ->
                assertEqual (T.unpack src ++ ": expected specific error message")
                  (Just "Cannot use empty list")
                  (errorCustom err)
              Right prog -> assertFailure (T.unpack src ++ ": expected parse error, got: " ++ show prog)

      , testCase "valid destructuring and array literals continue to be accepted" $ do
          assertParsesOkExpr "$x = []"
          assertParsesOkExpr "$x = [1, 2, 3]"
          assertParsesOkExpr "foo([])"
          assertParsesOkExpr "[$a] = $arr"
          assertParsesOkExpr "[$a, $b] = $arr"
          assertParsesOkExpr "[$a, , $b] = $arr"
          assertParsesOkExpr "[, $b] = $arr"
          assertParsesOkExpr "[[$a]] = $arr"
          assertParsesOkExpr "[\"k\" => $v] = $arr"
          assertParsesOkExpr "list($a) = $arr"
          assertParsesOkExpr "list($a, $b) = $arr"
          assertParsesOkExpr "list($a, , $b) = $arr"
          assertParsesOkExpr "list(, $b) = $arr"
          assertParsesOkExpr "list(list($a)) = $arr"
          assertParsesOkExpr "list(\"k\" => $v) = $arr"
      ]

  , testCase "Public expression entry points accept closures with return statements (Issue #321)" $ do
      let assertEntryOk name p src =
            case Lexer.runPHPParser (Lexer.sc *> p) "test.php" src of
              Left err -> assertFailure (name ++ " failed to parse " ++ T.unpack src ++ ": " ++ show err)
              Right _ -> pure ()

      assertEntryOk "parseExpr" ExprParser.parseExpr "function () { return 1; }"
      assertEntryOk "parsePrimaryExpr" ExprParser.parsePrimaryExpr "function () { return 1; }"
      assertEntryOk "parseArg" ExprParser.parseArg "function () { return 1; }"
      assertEntryOk "parseCallArgs" ExprParser.parseCallArgs "(function () { return 1; })"
      assertEntryOk "parseMatchArm" ExprParser.parseMatchArm "default => function () { return 1; }"
      assertEntryOk "parseArrayItem" ExprParser.parseArrayItem "function () { return 1; }"
      assertEntryOk "parseAttributes" ExprParser.parseAttributes "#[A(function () { return 1; })]"
      assertEntryOk "parseAttributeGroup" ExprParser.parseAttributeGroup "#[A(function () { return 1; })]"
      assertEntryOk "parseAttribute" ExprParser.parseAttribute "A(function () { return 1; })"
      assertEntryOk "parseLiteral" ExprParser.parseLiteral "\"prefix{$f(function () { return 1; })}suffix\""

  , testCase "Public expression entry points defer folded closure diagnostics (Issue #463)" $ do
      let assertEntry name p src expectOk =
            case Lexer.runPHPParser (Lexer.sc *> p) "test.php" src of
              Left err ->
                if expectOk
                  then assertFailure (name ++ " failed: " ++ show err)
                  else pure ()
              Right _ ->
                if expectOk
                  then pure ()
                  else assertFailure (name ++ " should reject: " ++ T.unpack src)
          stmtParser = Statement.parseStmtWithConst
          memberParser = Statement.parseClassMember
          grammar = Grammar
            { gBody = pure []
            , gMember = const memberParser
            , gParam = Statement.parseParamInContext Statement.NonConstructorParam
            }
          okSrc = "false && function ($x = function () {}) {}"
      assertEntry "parseExprWith" (ExprParser.parseExprWith stmtParser memberParser) okSrc True
      assertEntry "parseExprWithContext" (ExprParser.parseExprWithContext stmtParser (const memberParser)) okSrc True
      assertEntry "parseExprWithContextAndBody" (ExprParser.parseExprWithContextAndBody (pure []) (const memberParser)) okSrc True
      assertEntry "parseExprWithGrammar" (ExprParser.parseExprWithGrammar grammar) okSrc True
      assertEntry "parseExprWith" (ExprParser.parseExprWith stmtParser memberParser) "true && function ($x = function () {}) {}" False

  , testCase "Closure and arrow function parameters share unified parameter validation (Issue #321)" $ do
      forM_
        [ "<?php $f = function (public $x) {};"
        , "<?php $f = fn (public $x) => 1;"
        , "<?php $f = function (readonly int $x) {};"
        , "<?php $f = fn (readonly int $x) => 1;"
        , "<?php $f = function (private(set) int $x) {};"
        , "<?php $f = fn (private(set) int $x) => 1;"
        , "<?php $f = function (public private(set) int $x) {};"
        , "<?php $f = fn (public private(set) int $x) => 1;"
        , "<?php $f = function (final public $x) {};"
        , "<?php $f = fn (final public $x) => 1;"
        ] $ \src -> do
          case parseProgram "test.php" src of
            Left err -> do
              let errMsg = show (formatParseError err)
              assertBool ("Expected promoted property outside constructor error in: " ++ errMsg)
                (T.isInfixOf "Cannot declare promoted property outside a constructor" (T.pack errMsg))
            Right prog -> assertFailure (T.unpack src ++ ": expected parse failure, got: " ++ show prog)

  , testCase "Parameters in closures and arrow functions accept attributes with static closures (Issue #321)" $ do
      let cases =
            [ "<?php $f = function (#[A(static function () { return 1; })] $x) {};"
            , "<?php $f = fn (#[A(static function () { return 1; })] $x) => 1;"
            ]
      forM_ cases $ \src -> do
        case parseProgram "issue321.php" src of
          Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
          Right ast -> case parseProgram "issue321.php" (prettyPrint ast) of
            Left err -> assertFailure ("Pretty-printed round-trip failed: " ++ show (formatParseError err))
            Right reparsed -> assertEqual (T.unpack src)
              (stripAnnotations ast) (stripAnnotations reparsed)

  , testGroup "Postfix, operand, and dereference constraints (Issues #446, #447, #449, #450, #451, #452, #467, #468, #473)"
      [ testCase "rejects by-reference destructuring from non-referenceable values (Issue #446)" $ do
          forM_
            [ "<?php list(&$a, $b) = [1, 2];"
            , "<?php [&$a, $b] = [1, 2];"
            , "<?php [&$a] = array(1);"
            , "<?php [[&$a]] = [[1]];"
            , "<?php list($x, list(&$a)) = [1, [2]];"
            , "<?php [&$a] = $o?->p;"
            , "<?php [&$a] = 'abc';"
            , "<?php [&$a] = 1;"
            , "<?php [&$a] = $b = $arr;"
            , "<?php [&$a] = 'abc'[0];"
            , "<?php [&$a] = [1][0];"
            , "<?php [&$a] = (new C())->p;"
            ] assertRejectsProgram
          forM_
            [ "<?php list(&$a) = $arr;"
            , "<?php [&$a, $b] = $arr;"
            , "<?php [&$a] = ($arr);"
            , "<?php [&$a] = $arr[0];"
            , "<?php [&$a] = $o->p;"
            , "<?php [&$a] = f();"
            , "<?php [&$a] = f()->p;"
            , "<?php foreach ([1] as [&$a]) {}"
            ] assertRoundTripsProgram

      , testCase "rejects unpacking non-array scalar and null literals in array literals (Issue #447)" $ do
          forM_
            [ "<?php $a = [...'abc'];"
            , "<?php $a = [...\"abc\"];"
            , "<?php $a = [...null];"
            , "<?php $a = [...1];"
            , "<?php $a = [...1.5];"
            , "<?php $a = [...true];"
            , "<?php $a = [...false];"
            , "<?php $a = [...-1];"
            , "<?php $a = [...('abc')];"
            , "<?php $a = [...<<<E\nhi\nE];"
            , "<?php $a = [...<<<'E'\nhi\nE];"
            , "<?php $a = array(...'abc');"
            , "<?php const A = [...'abc'];"
            ] assertRejectsProgram
          forM_
            [ "<?php $a = [...[1, 2]];"
            , "<?php $a = [...array(1, 2)];"
            , "<?php $a = [...$b];"
            , "<?php $a = [...\"a$b\"];"
            , "<?php $a = [...f()];"
            , "<?php $a = [...FOO];"
            , "<?php $a = [...(int)'1'];"
            , "<?php f(...'abc');"
            , "<?php f(...1);"
            ] assertRoundTripsProgram

      , testCase "rejects unparenthesized arrow functions on the right of |> (Issue #449)" $ do
          forM_
            [ "<?php $x = 'hi' |> fn($n) => $n;"
            , "<?php $x = 'hi' |> static fn($n) => $n;"
            , "<?php $x = 'hi' |> #[A] fn($n) => $n;"
            , "<?php $x = 'hi' |> $f |> fn($n) => $n;"
            , "<?php $x = 'hi' |> fn($n) => $n + 1;"
            ] assertRejectsProgram
          forM_
            [ "<?php $x = 'hi' |> (fn($n) => $n);"
            , "<?php $x = 'hi' |> (static fn($n) => $n);"
            , "<?php $x = 'hi' |> strlen(...);"
            , "<?php $x = 'hi' |> function($n) { return $n; };"
            , "<?php $x = fn($n) => $n |> $f;"
            , "<?php $x = 'hi' |> (fn($n) => $n)();"
            , "<?php $x = 'hi' |> $a = fn($n) => $n;"
            , "<?php $x = 'hi' |> !$f;"
            ] assertRoundTripsProgram

      , testCase "rejects assignment and write targets on parenthesized expressions (Issue #450)" $ do
          forM_
            [ "<?php ($x) = 1;"
            , "<?php ($a->b) = 1;"
            , "<?php ($x) += 1;"
            , "<?php ($x) ??= 1;"
            , "<?php ($x) =& $y;"
            , "<?php ([$a]) = $b;"
            , "<?php (($a)) = 1;"
            , "<?php unset(($a));"
            , "<?php foreach ($x as ($v)) {}"
            , "<?php foreach ($x as ($k) => $v) {}"
            , "<?php foreach ($x as $k => &($v)) {}"
            , "<?php $x = [&($a)];"
            , "<?php $a = &($b);"
            ] assertRejectsProgram
          forM_
            [ "<?php $x = 1;"
            , "<?php ($a)->b = 1;"
            , "<?php ($a)[0] = 1;"
            , "<?php ($a)::$b = 1;"
            , "<?php ($a->b)->c = 1;"
            , "<?php (($a))->b = 1;"
            , "<?php (f())->bar = 1;"
            , "<?php [($a)] = $b;"
            , "<?php list(($a)) = $b;"
            , "<?php unset(($a)->b, ($a)[0]);"
            , "<?php foreach ($x as ($a)->b) {}"
            , "<?php $x = [&($a)->b];"
            , "<?php $x = &($a)->b;"
            , "<?php ($a = 1);"
            ] assertRoundTripsProgram

      , testCase "rejects list() used outside destructuring assignments and foreach values (Issue #451)" $ do
          forM_
            [ "<?php $x = list($a, $b);"
            , "<?php list($a, $b);"
            , "<?php $y = match (list($a, $b)) { default => 1 };"
            , "<?php $x = [list($a)];"
            , "<?php return list($a);"
            , "<?php (list($a)) = [1];"
            , "<?php list($a) += [1];"
            , "<?php list($a) =& $b;"
            , "<?php isset(list($a));"
            , "<?php empty(list($a));"
            , "<?php unset(list($a));"
            , "<?php foreach ($arr as &list($a, $b)) {}"
            , "<?php foreach ($arr as list($a, $b) => $v) {}"
            , "<?php [list($a)] = [[1]];"
            , "<?php list([$a]) = [[1]];"
            ] assertRejectsProgram
          forM_
            [ "<?php list($a, $b) = [1, 2];"
            , "<?php $y = list($a, $b) = [1, 2];"
            , "<?php list($a, list($b, $c)) = [1, [2, 3]];"
            , "<?php $a && list($b) = $c;"
            , "<?php 1 + list($a) = $b;"
            , "<?php foreach ($arr as list($a, $b)) {}"
            , "<?php foreach ($arr as $k => list($a, $b)) {}"
            ] assertRoundTripsProgram

      , testCase "rejects argument unpacking after named arguments (Issue #452)" $ do
          forM_
            [ "<?php f(name: $v, ...$rest);"
            , "<?php f(...$a, name: $b, ...$c);"
            , "<?php f(name: $b, ...$c, name2: $d);"
            , "<?php new Foo(name: $v, ...$rest);"
            , "<?php $o->m(name: $v, ...$rest);"
            ] assertRejectsProgram
          forM_
            [ "<?php f(...$rest, name: $v);"
            , "<?php f(...$rest);"
            , "<?php f(1, ...$a, name: $v);"
            , "<?php f(...$a, ...$b);"
            ] assertRoundTripsProgram

      , testCase "rejects increment and decrement on parenthesized operands (Issue #467)" $ do
          forM_
            [ "<?php ++($a);"
            , "<?php ($a)--;"
            , "<?php --($a);"
            , "<?php ($a)++;"
            , "<?php ++($a->b);"
            , "<?php ($a->b)++;"
            , "<?php ++($a[0]);"
            , "<?php ($a[0])--;"
            , "<?php ++(C::$x);"
            , "<?php (C::$x)++;"
            ] assertRejectsProgram
          forM_
            [ "<?php ++$a;"
            , "<?php $a--;"
            , "<?php ++($a)->b;"
            , "<?php ($a)->b++;"
            , "<?php ++($a)[0];"
            , "<?php ($a)[0]--;"
            ] assertRoundTripsProgram

      , testCase "rejects isset() on calls, non-variable expressions, and empty dimensions (Issue #468)" $ do
          forM_
            [ "<?php $x = isset(f());"
            , "<?php $x = isset($a, f());"
            , "<?php $x = isset($a->m());"
            , "<?php $x = isset($a?->m());"
            , "<?php $x = isset(C::m());"
            , "<?php $x = isset(1);"
            , "<?php $x = isset(C::X);"
            , "<?php $x = isset(FOO);"
            , "<?php $x = isset($a + $b);"
            , "<?php $x = isset($a[]);"
            , "<?php $x = isset($a[][0]);"
            , "<?php $x = isset($a[]->b);"
            ] assertRejectsProgram
          forM_
            [ "<?php $x = isset($a);"
            , "<?php $x = isset(($a));"
            , "<?php $x = isset($a->b);"
            , "<?php $x = isset($a[0]);"
            , "<?php $x = isset(C::$x);"
            , "<?php $x = isset($a?->b, $a?->b->c, $a?->b[0]);"
            , "<?php $x = isset(f()->b, f()[0]);"
            , "<?php $x = isset(($a)->b, ($a)[0]);"
            , "<?php $x = isset('abc'[0], [1][0], C::X[0]);"
            , "<?php $x = isset((new C)->x, new C()->x);"
            , "<?php $x = empty(f());"
            ] assertRoundTripsProgram

      , testCase "rejects postfix operations on numeric literals and non-dereferenceable primaries (Issue #473)" $ do
          forM_
            [ "<?php 1();"
            , "<?php 1.5();"
            , "<?php $x = 1->x;"
            , "<?php $x = 1?->x;"
            , "<?php $x = 1[0];"
            , "<?php $x = 1::X;"
            , "<?php $x = 1.5->x;"
            , "<?php $x = 1.5[0];"
            , "<?php $x = <<<E\nabc\nE\n[0];"
            , "<?php $x = function() {}();"
            , "<?php $x = isset($a)();"
            , "<?php $x = empty($a)->x;"
            , "<?php $x = eval('1')[0];"
            , "<?php $x = exit(0)->x;"
            ] assertRejectsProgram
          forM_
            [ "<?php $f();"
            , "<?php $o->m();"
            , "<?php 'abc'[0];"
            , "<?php 'strlen'('a');"
            , "<?php [1, 2][0];"
            , "<?php (1)();"
            , "<?php (1.5)();"
            , "<?php $x = (1)->x;"
            , "<?php $x = (1)[0];"
            , "<?php $x = (function() {})();"
            , "<?php $x = (<<<E\nabc\nE\n)[0];"
            , "<?php $x = (exit(...))(0);"
            ] assertRoundTripsProgram
      ]

  , testGroup "Dynamic static property fetch and static call (Issue #442)"
      [ testCase "accepts and round-trips dynamic static fetches and calls" $ do
          forM_
            [ "<?php $x = Foo::${'bar'};"
            , "<?php $x = Foo::${$k};"
            , "<?php $x = Foo::${'bar'}();"
            , "<?php $x = (new Foo())::${'K'};"
            , "<?php $x = $cls::${'K'};"
            , "<?php $x = Foo::$$k;"
            , "<?php $x = Foo::$$$k;"
            , "<?php $x = Foo::$${'bar'};"
            , "<?php $x = Foo::${$k}();"
            , "<?php $x = Foo::$$k();"
            , "<?php $x = Foo::${'bar'}(...);"
            , "<?php $x = Foo::${'a' . 'b'};"
            , "<?php Foo::${'bar'} = 1;"
            , "<?php Foo::$$k = 1;"
            , "<?php unset(Foo::${'bar'});"
            , "<?php $x = isset(Foo::${$k});"
            , "<?php $x = isset(Foo::$$k);"
            , "<?php Foo::${'bar'}++;"
            , "<?php $x =& Foo::${'bar'};"
            , "<?php $x = new Foo::${'bar'}();"
            , "<?php $x = new Foo::$$k();"
            , "<?php $x = $a instanceof Foo::${'bar'};"
            , "<?php $x = $a instanceof Foo::$$k;"
            , "<?php $x = (Foo::${'bar'})();"
            , "<?php $x = Foo::${'bar'}[0];"
            , "<?php $x = static::${'bar'};"
            , "<?php $x = Foo::$ {'bar'};"
            , "<?php $x = Foo::$bar;"
            , "<?php $x = Foo::$bar();"
            , "<?php $x = Foo::{$k};"
            , "<?php $x = $o->${'m'}();"
            ] $ \src -> case parseProgram "issue442.php" src of
              Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
              Right ast -> case parseProgram "issue442.php" (prettyPrint ast) of
                Left err -> assertFailure (T.unpack src ++ " reparse failed: " ++ show (formatParseError err))
                Right reparsed -> assertEqual (T.unpack src ++ " round-trip")
                  (stripAnnotations ast) (stripAnnotations reparsed)

      , testCase "parenthesized call on dynamic static property stays distinct from static call" $ do
          callOnProp <- case parseExpression "issue442.php" "(Foo::${'bar'})()" of
            Left err -> assertFailure (show (formatParseError err)) >> fail "unreachable"
            Right e -> pure e
          staticCall <- case parseExpression "issue442.php" "Foo::${'bar'}()" of
            Left err -> assertFailure (show (formatParseError err)) >> fail "unreachable"
            Right e -> pure e
          assertBool "call on property differs from static call"
            (stripAnnotations callOnProp /= stripAnnotations staticCall)
          assertEqual "parenthesized call keeps parens" "(Foo::${'bar'})()" (prettyPrintExpr callOnProp)
          assertEqual "static call prints without parens" "Foo::${'bar'}()" (prettyPrintExpr staticCall)
          assertRoundTripExpr callOnProp
          assertRoundTripExpr staticCall

      , testCase "folds and transforms visit dynamic static property names" $ do
          case parseExpression "issue442.php" "$cls::${$k}" of
            Left err -> assertFailure (show (formatParseError err))
            Right expr -> do
              assertEqual "collects target and name variables" ["cls", "k"] (allVariables expr)
              let renamed = transformExpr (\case
                    ExprVar a (SimpleVar sv (VarName vn "k")) ->
                      ExprVar a (SimpleVar sv (VarName vn "renamed"))
                    e -> e) expr
              assertEqual "rewrites name variable" ["cls", "renamed"] (allVariables renamed)
              assertRoundTripExpr renamed

      , testCase "rejects invalid dynamic static property targets" $ do
          forM_
            [ "<?php $o?->c::${'bar'} = 1;"
            , "<?php $x = Foo::${};"
            , "<?php $x = Foo::$1;"
            ] assertRejectsProgram
      ]

  , testGroup "Dollar-brace string interpolation expressions (Issue #443)"
      [ testCase "accepts and round-trips dollar-brace expressions in strings, heredocs, and backticks" $ do
          forM_
            [ "<?php $x = \"a ${a + 1} b\";"
            , "<?php $x = \"a ${a->b} c\";"
            , "<?php $x = \"a ${a[0]} b\";"
            , "<?php $x = \"a ${f()} b\";"
            , "<?php $x = <<<EOT\n${a + 1}\nEOT;\n"
            , "<?php $x = \"a ${a['k']} b\";"
            , "<?php $x = \"a ${a[k]} b\";"
            , "<?php $x = \"a ${a[1 + 2]} b\";"
            , "<?php $x = \"a ${a[0] } b\";"
            , "<?php $x = \"a ${a [0]} b\";"
            , "<?php $x = \"a ${a [0][1]} b\";"
            , "<?php $x = \"a ${a [0] + 1} b\";"
            , "<?php $x = \"a ${ a} b\";"
            , "<?php $x = \"a ${a } b\";"
            , "<?php $x = \"a ${$a} b\";"
            , "<?php $x = \"a ${$a + 1} b\";"
            , "<?php $x = \"a ${'foo'} b\";"
            , "<?php $x = \"a ${echo} b\";"
            , "<?php $x = \"a ${list[0]} b\";"
            , "<?php $x = \"a ${a +\n1} b\";"
            , "<?php $x = <<<EOT\n${a[0]} and ${a + 1} and ${a [0]}\nEOT;\n"
            , "<?php $x = <<<EOT\n    ${a +\n1}\n    EOT;\n"
            , "<?php $x = `a ${a + 1} ${a[0]} b`;"
            , "<?php $x = \"a ${a} b\";"
            , "<?php $x = \"a $$name b\";"
            , "<?php $x = \"a \\${1} $b\";"
            , "<?php $x = \"a {\\$1} $b\";"
            ] $ \src -> case parseProgram "issue443.php" src of
              Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
              Right ast -> case parseProgram "issue443.php" (prettyPrint ast) of
                Left err -> assertFailure (T.unpack src ++ " reparse failed (" ++ T.unpack (prettyPrint ast) ++ "): " ++ show (formatParseError err))
                Right reparsed -> assertEqual (T.unpack src ++ " round-trip")
                  (stripAnnotations ast) (stripAnnotations reparsed)

      , testCase "disambiguates simple indexed interpolation from general dynamic variable expressions" $ do
          let parseExprOrFail src = case parseExpression "issue443.php" src of
                Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err)) >> fail "unreachable"
                Right e -> pure e

          simpleVar <- parseExprOrFail "\"${a}\""
          curlyVar <- parseExprOrFail "\"{$a}\""
          assertEqual "${a} matches {$a}" (stripAnnotations curlyVar) (stripAnnotations simpleVar)

          spacedIdent <- parseExprOrFail "\"${a }\""
          curlyDynIdent <- parseExprOrFail "\"{${a}}\""
          assertEqual "${a } parses as dynamic variable {${a}}" (stripAnnotations curlyDynIdent) (stripAnnotations spacedIdent)
          assertBool "${a } differs from {$a}" (stripAnnotations spacedIdent /= stripAnnotations curlyVar)

          indexedVar <- parseExprOrFail "\"${a[0]}\""
          curlyIndexed <- parseExprOrFail "\"{$a[0]}\""
          assertEqual "${a[0]} matches {$a[0]}" (stripAnnotations curlyIndexed) (stripAnnotations indexedVar)

          indexedConstKey <- parseExprOrFail "\"${a[k]}\""
          curlyConstKey <- parseExprOrFail "\"{$a[k]}\""
          assertEqual "${a[k]} uses constant key expression like {$a[k]}" (stripAnnotations curlyConstKey) (stripAnnotations indexedConstKey)

          spacedIndexed <- parseExprOrFail "\"${a [0]}\""
          curlyDynIndexed <- parseExprOrFail "\"{${a[0]}}\""
          assertEqual "${a [0]} parses as dynamic variable {${a[0]}}" (stripAnnotations curlyDynIndexed) (stripAnnotations spacedIndexed)
          assertBool "${a [0]} differs from {$a[0]}" (stripAnnotations spacedIndexed /= stripAnnotations curlyIndexed)

          dollarBraceVarVar <- parseExprOrFail "\"${$a}\""
          curlyVarVar <- parseExprOrFail "\"{$$a}\""
          literalDollarVar <- parseExprOrFail "\"$$a\""
          assertEqual "${$a} matches {$$a}" (stripAnnotations curlyVarVar) (stripAnnotations dollarBraceVarVar)
          assertBool "${$a} differs from literal-dollar $$a" (stripAnnotations dollarBraceVarVar /= stripAnnotations literalDollarVar)

          addExpr <- parseExprOrFail "\"${a + 1}\""
          curlyAddDyn <- parseExprOrFail "\"{${a + 1}}\""
          assertEqual "${a + 1} matches {${a + 1}}" (stripAnnotations curlyAddDyn) (stripAnnotations addExpr)

          assertEqual "allVariables on ${a[$k]}" ["a", "k"] . allVariables =<< parseExprOrFail "\"${a[$k]}\""
          assertEqual "allVariables on ${a + $b}" ["b"] . allVariables =<< parseExprOrFail "\"${a + $b}\""

      , testCase "rejects invalid dollar-brace interpolations" $ do
          forM_
            [ "<?php $x = \"${a[0][1]}\";"
            , "<?php $x = \"${a[0] + 1}\";"
            , "<?php $x = \"${a[0]->b}\";"
            , "<?php $x = \"${a[]}\";"
            , "<?php $x = \"${}\";"
            , "<?php $x = \"${ }\";"
            , "<?php $x = \"${echo }\";"
            , "<?php $x = \"${\";"
            ] assertRejectsProgram
      ]

  , testGroup "Curly string interpolation variable restriction (Issue #444)"
      [ testCase "rejects non-variable expressions in curly interpolation" $ do
          forM_
            [ "<?php $x = \"a {$a + 1} b\";"
            , "<?php $x = \"a {$a . $b} c\";"
            , "<?php $x = <<<EOT\n{$a + 1}\nEOT;\n"
            , "<?php $x = \"a {$a ? 'b' : 'c'} d\";"
            , "<?php $x = `a {$a + 1} b`;"
            , "<?php $x = \"{$a ?? $b}\";"
            , "<?php $x = \"{$a = 1}\";"
            , "<?php $x = \"{$a++}\";"
            , "<?php $x = \"{$a++->b}\";"
            , "<?php $x = \"{$a instanceof Foo}\";"
            , "<?php $x = \"{$a |> $f}\";"
            , "<?php $x = \"{$cls::C}\";"
            , "<?php $x = \"{$cls::{$c}}\";"
            , "<?php $x = \"{$cls::class}\";"
            , "<?php $x = \"{$a::C::D}\";"
            , "<?php $x = \"{$a[]}\";"
            , "<?php $x = \"{$a[][0]}\";"
            , "<?php $x = \"{$a->b[]}\";"
            , "<?php $x = \"{${'a'} + 1}\";"
            , "<?php $x = \"{$a?->m(...)}\";"
            , "<?php $x = \"{$}\";"
            , "<?php $x = \"{$1}\";"
            ] assertRejectsProgram

      , testCase "accepts and round-trips valid curly variable expressions" $ do
          forM_
            [ "<?php $x = \"a {$a->b} c\";"
            , "<?php $x = \"a {$a[0]} b\";"
            , "<?php $x = \"a {$a[1 + 2]} b\";"
            , "<?php $x = \"a {$a->m(1 + 2)->p[0]} b\";"
            , "<?php $x = \"a {$a?->m(1 + 2)} b\";"
            , "<?php $x = \"a {$a->{$b + 1}} b\";"
            , "<?php $x = \"a {$a()()} b\";"
            , "<?php $x = \"a {$a(...)} b\";"
            , "<?php $x = \"a {$$a} b\";"
            , "<?php $x = \"a {${a + 1}} b\";"
            , "<?php $x = \"a {${'a'}->b} b\";"
            , "<?php $x = \"a {$cls::$p} b\";"
            , "<?php $x = \"a {$cls::${'p'}} b\";"
            , "<?php $x = \"a {$cls::m()} b\";"
            , "<?php $x = \"a {$cls::{$m}()} b\";"
            , "<?php $x = \"a {$cls::C[0]} b\";"
            , "<?php $x = \"a {$cls::C->p} b\";"
            , "<?php $x = \"a {$cls::{$c}[0]} b\";"
            , "<?php $x = \"a {$cls::C::$p} b\";"
            , "<?php $x = <<<EOT\n{$a->m(\n1 + 2)}\nEOT;\n"
            , "<?php $x = `a {$a->b} c`;"
            ] $ \src -> case parseProgram "issue444.php" src of
              Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
              Right ast -> case parseProgram "issue444.php" (prettyPrint ast) of
                Left err -> assertFailure (T.unpack src ++ " reparse failed: " ++ show (formatParseError err))
                Right reparsed -> assertEqual (T.unpack src ++ " round-trip")
                  (stripAnnotations ast) (stripAnnotations reparsed)
      ]
  ]

assertRoundTripsProgram :: Text -> Assertion
assertRoundTripsProgram src =
  case parseProgram "test.php" src of
    Left err -> assertFailure (T.unpack src ++ ": " ++ show (formatParseError err))
    Right ast -> case parseProgram "test.php" (prettyPrint ast) of
      Left err -> assertFailure (T.unpack src ++ ": pretty-printed round-trip failed: " ++ show (formatParseError err))
      Right reparsed -> assertEqual (T.unpack src ++ ": round trip AST")
        (stripAnnotations ast) (stripAnnotations reparsed)

refAB :: Expr ()
refAB = ExprAssignRef ()
  (ExprVar () (SimpleVar () (VarName () "a")))
  (ExprVar () (SimpleVar () (VarName () "b")))

assertRoundTripExpr :: Expr (Annotated Span) -> Assertion
assertRoundTripExpr expr =
  case parseExpression "test.php" (prettyPrintExpr expr) of
    Left err -> assertFailure ("Reparse failed: " ++ show (formatParseError err))
    Right reparsed -> assertEqual "round trip AST" (stripAnnotations expr) (stripAnnotations reparsed)

assertParsesOkExpr :: Text -> Assertion
assertParsesOkExpr src = case parseExpression "test.php" src of
  Left err -> assertFailure (show (formatParseError err))
  Right _ -> pure ()

assertRejectsProgram :: Text -> Assertion
assertRejectsProgram src = case parseProgram "test.php" src of
  Left _ -> pure ()
  Right program -> assertFailure (T.unpack src ++ ": expected a parse error, got: " ++ show program)
