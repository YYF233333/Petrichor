import Basis.Form

/-
Which of two operators Godot applies first, for each two of them (01 §1.5). A question writes them behind each other
without parentheses, and with parentheses in the two ways, and says which of these gives the same. The values are such that the
two ways differ; they were found by trying all of `pool`. Where no three of these make a difference, as for `&` and `&`, the
pair is not asked: no program shows it.
-/

namespace Basis

/-- An operator beside another one. -/
inductive Op where
  /-- `a op b` -/
  | between (sign : String)
  /-- `op a` -/
  | before (sign : String)
  | is (type : String) | isNot (type : String) | as (type : String)
  /-- `a if c else 9`, of which the second operator stands before the `if`. -/
  | if_
  /-- `a if b else c`, of which the second operator stands behind the `else`. -/
  | else_
  deriving DecidableEq, Repr

/-- What the operands are, by their numbers. -/
def pool : List String := ["0", "1", "2", "3", "7", "-3", "2.5", "1e16", "0.1", "true", "false", "[1]", "[true, 5]", "[false, 2]", "\"a\"", "[[1], 1]"]

/-- An operator behind the value `left`. -/
def Op.behind (left : String) : Op → String
  | .between sign => left ++ " " ++ sign ++ " c"
  | .is type => left ++ " is " ++ type
  | .isNot type => left ++ " is not " ++ type
  | .as type => left ++ " as " ++ type
  | .if_ => left ++ " if c else 9"
  | .before _ | .else_ => ""

/-- Two operators behind each other: as they stand, the first one in parentheses, and the second one. -/
def groupings (first second : Op) : List String :=
  match first with
  | .between sign => let left := "a " ++ sign ++ " "
    [second.behind (left ++ "b"), second.behind ("(" ++ left ++ "b)"), left ++ "(" ++ second.behind "b" ++ ")"]
  | .before sign => [second.behind (sign ++ " b"), second.behind ("(" ++ sign ++ " b)"), sign ++ " (" ++ second.behind "b" ++ ")"]
  | .else_ => let last := if second matches .between _ | .if_ then "5" else "c"
    [second.behind ("a if b else " ++ last), second.behind ("(a if b else " ++ last ++ ")"), "a if b else (" ++ second.behind last ++ ")"]
  | _ => []

/-- `a op before b second c`, where `before` stands before an operand: as it stands, `before` only for `b`, which with the ranks of the
two others makes `out`, and for all behind it. -/
def prefixed (op before second : String) (left : Bool) : List String :=
  let inner := before ++ " b"
  ["a " ++ op ++ " " ++ inner ++ " " ++ second ++ " c",
   if left then "(a " ++ op ++ " (" ++ inner ++ ")) " ++ second ++ " c" else "a " ++ op ++ " ((" ++ inner ++ ") " ++ second ++ " c)",
   "a " ++ op ++ " (" ++ before ++ " (b " ++ second ++ " c))"]

/-- One line of a script: which of the last two of three expressions gives what the first one gives. -/
def lineOf (texts : List String) (values : List Nat) : String :=
  let args := ", ".intercalate (values.map fun n => (pool[n]?).getD "")
  "\tout += which([" ++ ", ".intercalate (texts.map fun t => "func(a, b, c): return " ++ t) ++ "], [" ++ args ++ "])\n"

/-- `1` where the first operator is applied first, `2` where the second one is. -/
def whichScript (lines : List String) : String :=
  "static func which(all: Array, values: Array) -> String:\n\tvar got := all.map(func(one): return str(one.callv(values)))\n" ++
  "\treturn \"?\" if got[1] == got[2] else \"1\" if got[0] == got[1] else \"2\" if got[0] == got[2] else \"?\"\n" ++
  "static func f():\n\tvar out := \"\"\n" ++ String.join lines ++ "\treturn out\n"

/-- A first operator, and each second one with the numbers of three values. -/
abbrev Beside := Op × List (Op × List Nat)

/-- Every two operators for which some values tell the order. -/
def beside : List Beside := [
  (.between "**", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 2]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [0, 0, 1]), (.between ">>", [0, 0, 1]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 2]),
    (.between "|", [0, 0, 1]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]),
    (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.as "bool", [0, 0, 0]), (.is "int", [0, 0, 0]), (.isNot "int", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "*", [
    (.between "**", [0, 0, 0]), (.between "*", [3, 8, 7]), (.between "/", [2, 1, 2]), (.between "%", [2, 1, 2]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [6, 0, 0]), (.between ">>", [2, 1, 1]), (.between "&", [2, 1, 1]), (.between "^", [0, 0, 1]),
    (.between "|", [0, 0, 1]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]),
    (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.is "int", [0, 0, 0]), (.isNot "int", [0, 0, 0]), (.as "int", [2, 6, 0]), (.if_, [0, 0, 0])]),
  (.between "/", [
    (.between "**", [0, 1, 0]), (.between "*", [0, 6, 0]), (.between "/", [0, 6, 0]), (.between "%", [1, 3, 2]), (.between "+", [0, 1, 1]),
    (.between "-", [0, 1, 2]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 2, 1]), (.between "&", [1, 3, 1]), (.between "^", [0, 1, 2]),
    (.between "|", [0, 1, 1]), (.between "==", [0, 1, 0]), (.between "!=", [0, 1, 0]), (.between "<", [0, 1, 0]),
    (.between "<=", [0, 1, 0]), (.between ">", [0, 1, 0]), (.between ">=", [0, 1, 0]), (.between "in", [0, 1, 11]),
    (.between "not in", [0, 1, 11]), (.between "and", [0, 1, 0]), (.between "&&", [0, 1, 0]), (.between "or", [0, 1, 0]),
    (.between "||", [0, 1, 0]), (.isNot "int", [0, 1, 0]), (.as "int", [2, 6, 0]), (.is "bool", [0, 1, 0]), (.if_, [0, 0, 0])]),
  (.between "%", [
    (.between "**", [0, 1, 0]), (.between "*", [1, 1, 2]), (.between "/", [1, 4, 2]), (.between "%", [1, 3, 2]), (.between "+", [0, 1, 1]),
    (.between "-", [0, 1, 2]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 4, 1]), (.between "&", [1, 2, 2]), (.between "^", [0, 1, 2]),
    (.between "|", [0, 1, 1]), (.between "==", [0, 1, 0]), (.between "!=", [0, 1, 0]), (.between "<", [0, 1, 0]),
    (.between "<=", [0, 1, 0]), (.between ">", [0, 1, 0]), (.between ">=", [0, 1, 0]), (.between "in", [0, 1, 11]),
    (.between "not in", [0, 1, 11]), (.between "and", [0, 1, 0]), (.between "&&", [0, 1, 0]), (.between "or", [0, 1, 0]),
    (.between "||", [0, 1, 0]), (.as "int", [0, 6, 0]), (.is "bool", [0, 1, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [0, 1, 0])]),
  (.between "+", [
    (.between "**", [1, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [1, 1, 7]),
    (.between "-", [1, 1, 7]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [1, 0, 1]),
    (.between "|", [1, 0, 1]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]),
    (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.is "bool", [0, 0, 0]), (.if_, [1, 0, 0]), (.isNot "bool", [0, 0, 0]), (.as "bool", [0, 0, 0])]),
  (.between "-", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [0, 1, 1]), (.between "&", [0, 1, 1]), (.between "^", [0, 0, 1]),
    (.between "|", [0, 0, 1]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]),
    (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.isNot "bool", [0, 0, 0]), (.as "bool", [0, 0, 0]), (.is "int", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "<<", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [0, 0, 1]),
    (.between "|", [0, 0, 1]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]),
    (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.as "bool", [0, 0, 0]), (.is "int", [0, 0, 0]), (.isNot "int", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between ">>", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [0, 0, 1]),
    (.between "|", [0, 0, 1]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]),
    (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.is "int", [0, 0, 0]), (.isNot "int", [0, 0, 0]), (.as "int", [0, 6, 0]), (.if_, [0, 0, 0])]),
  (.between "&", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 1, 2]), (.between "/", [1, 2, 2]), (.between "%", [1, 3, 3]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 2, 1]), (.between "^", [0, 0, 1]), (.between "|", [0, 0, 1]),
    (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]), (.between "<=", [0, 0, 0]),
    (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]), (.between "not in", [0, 0, 11]),
    (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]), (.between "||", [0, 0, 0]),
    (.isNot "int", [0, 0, 0]), (.as "int", [0, 6, 0]), (.is "bool", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "^", [
    (.between "**", [1, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [1, 0, 1]),
    (.between "-", [1, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "|", [1, 0, 1]),
    (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]), (.between "<=", [0, 0, 0]),
    (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]), (.between "not in", [0, 0, 11]),
    (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]), (.between "||", [0, 0, 0]), (.as "int", [0, 6, 0]),
    (.is "bool", [0, 0, 0]), (.if_, [1, 0, 0]), (.isNot "bool", [0, 0, 0])]),
  (.between "|", [
    (.between "**", [1, 0, 5]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [1, 0, 1]),
    (.between "-", [1, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [1, 0, 1]),
    (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]), (.between "<=", [0, 0, 0]),
    (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]), (.between "not in", [0, 0, 11]),
    (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]), (.between "||", [0, 0, 0]),
    (.is "bool", [0, 0, 0]), (.if_, [2, 0, 0]), (.isNot "bool", [0, 0, 0]), (.as "bool", [0, 0, 0])]),
  (.between "==", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [0, 0, 9]), (.between "!=", [0, 0, 9]), (.between "<", [10, 9, 10]),
    (.between "<=", [10, 9, 9]), (.between ">", [10, 9, 9]), (.between ">=", [10, 9, 10]), (.between "in", [10, 9, 11]),
    (.between "not in", [10, 9, 11]), (.between "and", [10, 9, 0]), (.between "&&", [10, 9, 0]), (.between "or", [10, 9, 1]),
    (.between "||", [10, 9, 1]), (.isNot "bool", [10, 9, 0]), (.as "bool", [0, 0, 0]), (.is "int", [10, 9, 0]), (.if_, [0, 0, 0])]),
  (.between "!=", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [0, 0, 9]), (.between "!=", [0, 0, 9]), (.between "<", [9, 9, 10]),
    (.between "<=", [9, 9, 9]), (.between ">", [9, 9, 9]), (.between ">=", [9, 9, 10]), (.between "in", [9, 9, 11]),
    (.between "not in", [9, 9, 11]), (.between "and", [9, 9, 0]), (.between "&&", [9, 9, 0]), (.between "or", [9, 9, 1]),
    (.between "||", [9, 9, 1]), (.as "bool", [0, 0, 0]), (.is "int", [9, 9, 0]), (.isNot "int", [9, 9, 0]), (.if_, [0, 0, 0])]),
  (.between "<", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [9, 9, 10]), (.between "!=", [9, 9, 9]), (.between "<", [9, 9, 9]),
    (.between "<=", [9, 9, 9]), (.between ">", [0, 0, 9]), (.between ">=", [9, 9, 10]), (.between "in", [9, 9, 13]),
    (.between "not in", [9, 9, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [9, 9, 1]),
    (.between "||", [9, 9, 1]), (.is "int", [0, 0, 0]), (.isNot "int", [9, 9, 0]), (.as "int", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "<=", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [10, 9, 10]), (.between "!=", [10, 9, 9]), (.between "<", [10, 9, 9]),
    (.between "<=", [10, 9, 10]), (.between ">", [10, 9, 9]), (.between ">=", [0, 0, 9]), (.between "in", [10, 9, 11]),
    (.between "not in", [10, 9, 12]), (.between "and", [10, 9, 0]), (.between "&&", [10, 9, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.isNot "int", [0, 0, 0]), (.as "int", [0, 0, 0]), (.is "bool", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between ">", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [10, 9, 10]), (.between "!=", [10, 9, 9]), (.between "<", [9, 9, 10]),
    (.between "<=", [9, 9, 9]), (.between ">", [9, 9, 9]), (.between ">=", [9, 9, 10]), (.between "in", [9, 9, 11]),
    (.between "not in", [9, 9, 11]), (.between "and", [9, 9, 0]), (.between "&&", [9, 9, 0]), (.between "or", [9, 9, 1]),
    (.between "||", [9, 9, 1]), (.as "int", [0, 0, 0]), (.is "bool", [9, 9, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [9, 9, 0])]),
  (.between ">=", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [9, 9, 10]), (.between "!=", [9, 9, 9]), (.between "<", [9, 9, 9]),
    (.between "<=", [9, 9, 10]), (.between ">", [9, 9, 9]), (.between ">=", [10, 9, 10]), (.between "in", [9, 9, 11]),
    (.between "not in", [9, 9, 12]), (.between "and", [9, 9, 0]), (.between "&&", [9, 9, 0]), (.between "or", [10, 9, 1]),
    (.between "||", [10, 9, 1]), (.is "bool", [10, 9, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [9, 9, 0]), (.as "bool", [0, 0, 0])]),
  (.between "in", [
    (.between "+", [0, 11, 11]), (.between "==", [0, 11, 9]), (.between "!=", [0, 11, 9]), (.between "<", [0, 11, 9]),
    (.between "<=", [0, 11, 9]), (.between ">", [0, 11, 9]), (.between ">=", [0, 11, 9]), (.between "in", [0, 11, 11]),
    (.between "not in", [0, 11, 11]), (.between "and", [0, 11, 0]), (.between "&&", [0, 11, 0]), (.between "or", [0, 11, 0]),
    (.between "||", [0, 11, 0]), (.isNot "bool", [0, 11, 0]), (.as "bool", [0, 11, 0]), (.is "int", [0, 11, 0]), (.if_, [0, 0, 0])]),
  (.between "not in", [
    (.between "+", [0, 11, 11]), (.between "==", [0, 11, 9]), (.between "!=", [0, 11, 9]), (.between "<", [0, 11, 9]),
    (.between "<=", [0, 11, 9]), (.between ">", [0, 11, 9]), (.between ">=", [0, 11, 9]), (.between "in", [0, 11, 11]),
    (.between "not in", [0, 11, 11]), (.between "and", [0, 11, 0]), (.between "&&", [0, 11, 0]), (.between "or", [0, 11, 0]),
    (.between "||", [0, 11, 0]), (.as "bool", [0, 11, 0]), (.is "int", [0, 11, 0]), (.isNot "int", [0, 11, 0]), (.if_, [0, 0, 0])]),
  (.between "and", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 0]), (.between "%", [0, 0, 0]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [0, 0, 10]), (.between "!=", [0, 0, 9]), (.between "<", [0, 0, 9]),
    (.between "<=", [0, 0, 9]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 10]), (.between "in", [0, 0, 13]),
    (.between "not in", [0, 0, 11]), (.between "or", [0, 0, 1]), (.between "||", [0, 0, 1]), (.is "int", [1, 0, 0]),
    (.isNot "int", [0, 0, 0]), (.as "int", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "&&", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 0]), (.between "%", [0, 0, 0]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [0, 0, 10]), (.between "!=", [0, 0, 9]), (.between "<", [0, 0, 9]),
    (.between "<=", [0, 0, 9]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 10]), (.between "in", [0, 0, 13]),
    (.between "not in", [0, 0, 11]), (.between "or", [0, 0, 1]), (.between "||", [0, 0, 1]), (.isNot "int", [0, 0, 0]),
    (.as "int", [0, 0, 0]), (.is "bool", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "or", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [1, 0, 10]), (.between "!=", [1, 0, 9]), (.between "<", [1, 0, 9]),
    (.between "<=", [1, 0, 10]), (.between ">", [1, 0, 9]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 13]),
    (.between "not in", [0, 0, 13]), (.between "and", [1, 0, 0]), (.between "&&", [1, 0, 0]), (.as "int", [0, 0, 0]),
    (.is "bool", [0, 0, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [0, 0, 0])]),
  (.between "||", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [1, 0, 10]), (.between "!=", [1, 0, 9]), (.between "<", [1, 0, 9]),
    (.between "<=", [1, 0, 10]), (.between ">", [1, 0, 9]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 13]),
    (.between "not in", [0, 0, 13]), (.between "and", [1, 0, 0]), (.between "&&", [1, 0, 0]), (.is "bool", [0, 0, 0]), (.if_, [0, 0, 0]),
    (.isNot "bool", [0, 0, 0]), (.as "bool", [0, 11, 0])]),
  (.else_, [
    (.between "**", [0, 1, 0]), (.between "*", [0, 1, 6]), (.between "/", [0, 1, 6]), (.between "%", [1, 1, 1]), (.between "+", [0, 1, 1]),
    (.between "-", [0, 1, 1]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 1, 1]), (.between "&", [1, 1, 0]), (.between "^", [0, 1, 1]),
    (.between "|", [0, 1, 1]), (.between "==", [0, 1, 0]), (.between "!=", [0, 1, 0]), (.between "<", [0, 1, 0]),
    (.between "<=", [0, 1, 0]), (.between ">", [0, 1, 0]), (.between ">=", [0, 1, 0]), (.between "in", [0, 1, 11]),
    (.between "not in", [0, 1, 11]), (.between "and", [0, 1, 0]), (.between "&&", [0, 1, 0]), (.between "or", [0, 1, 0]),
    (.between "||", [0, 1, 0]), (.is "int", [0, 1, 0]), (.as "bool", [0, 1, 0]), (.if_, [0, 1, 0])]),
  (.before "+", [
    (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]), (.between "<=", [0, 0, 0]),
    (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]), (.between "not in", [0, 0, 11]),
    (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]), (.between "||", [0, 0, 0]), (.as "int", [0, 9, 0])]),
  (.before "-", [
    (.between "**", [0, 0, 0]), (.between "+", [0, 0, 1]), (.between "-", [0, 0, 1]), (.between ">>", [0, 1, 1]), (.between "&", [0, 1, 1]),
    (.between "^", [0, 0, 1]), (.between "|", [0, 0, 1]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]),
    (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]), (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]),
    (.between "||", [0, 0, 0]), (.as "int", [0, 9, 0]), (.if_, [0, 0, 0])]),
  (.before "~", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 2]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [0, 0, 1]), (.between "&", [0, 0, 0]), (.between "|", [0, 0, 1]), (.between "==", [0, 0, 0]),
    (.between "!=", [0, 0, 0]), (.between "<", [0, 0, 0]), (.between "<=", [0, 0, 0]), (.between ">", [0, 0, 0]),
    (.between ">=", [0, 0, 0]), (.between "in", [0, 0, 11]), (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]),
    (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 0]), (.between "||", [0, 0, 0]), (.as "int", [0, 6, 0]), (.if_, [0, 0, 0])]),
  (.before "not", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 9, 10]),
    (.between "<=", [0, 9, 9]), (.between ">", [0, 9, 9]), (.between ">=", [0, 9, 10]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 1]),
    (.between "||", [0, 0, 1]), (.as "int", [0, 0, 0]), (.is "bool", [0, 9, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [0, 9, 0])]),
  (.before "!", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 1]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 0]),
    (.between "-", [0, 0, 0]), (.between "<<", [0, 0, 0]), (.between ">>", [0, 0, 0]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 0]),
    (.between "|", [0, 0, 0]), (.between "==", [0, 0, 0]), (.between "!=", [0, 0, 0]), (.between "<", [0, 9, 10]),
    (.between "<=", [0, 9, 9]), (.between ">", [0, 9, 9]), (.between ">=", [0, 9, 10]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 1]),
    (.between "||", [0, 0, 1]), (.as "bool", [0, 11, 0]), (.is "int", [0, 6, 0]), (.isNot "int", [0, 6, 0]), (.if_, [0, 0, 0])])]

/-- An operator, one that stands before its operand and binds looser, and each third one with three values. -/
def third : List (String × String × List (String × List Nat)) := [
  ("==", "not", [
    ("%", [9, 0, 1]), (">>", [9, 0, 0]), ("==", [9, 0, 0]), (">", [9, 9, 9]), ("and", [9, 0, 0]), ("**", [9, 0, 0]), ("+", [9, 0, 0]),
    ("&", [9, 0, 0]), ("!=", [9, 0, 0]), (">=", [9, 9, 10]), ("&&", [9, 0, 0]), ("*", [9, 0, 0]), ("-", [9, 0, 0]), ("^", [9, 0, 0]),
    ("<", [9, 9, 10]), ("in", [9, 0, 11]), ("or", [9, 0, 1]), ("/", [9, 0, 1]), ("<<", [9, 0, 0]), ("|", [9, 0, 0]), ("<=", [9, 9, 9]),
    ("not in", [9, 0, 11]), ("||", [9, 0, 1])]),
  ("!=", "not", [
    ("**", [9, 0, 0]), ("+", [9, 0, 0]), ("&", [9, 0, 0]), ("!=", [9, 0, 0]), (">=", [10, 9, 10]), ("&&", [10, 0, 0]), ("*", [9, 0, 0]),
    ("-", [9, 0, 0]), ("^", [9, 0, 0]), ("<", [10, 9, 10]), ("in", [9, 0, 13]), ("or", [10, 0, 1]), ("/", [9, 0, 1]), ("<<", [9, 0, 0]),
    ("|", [9, 0, 0]), ("<=", [10, 9, 9]), ("not in", [9, 0, 13]), ("||", [10, 0, 1]), ("%", [9, 0, 1]), (">>", [9, 0, 0]),
    ("==", [9, 0, 0]), (">", [10, 9, 9]), ("and", [10, 0, 0])]),
  ("<", "not", [
    ("*", [9, 0, 0]), ("-", [9, 0, 0]), ("^", [9, 0, 0]), ("<", [9, 9, 9]), ("in", [9, 0, 13]), ("or", [9, 0, 1]), ("/", [9, 0, 1]),
    ("<<", [9, 0, 0]), ("|", [9, 0, 0]), ("<=", [9, 9, 9]), ("not in", [9, 0, 11]), ("||", [9, 0, 1]), ("%", [9, 0, 1]), (">>", [9, 0, 0]),
    ("==", [9, 9, 10]), (">", [10, 9, 9]), ("and", [10, 0, 0]), ("**", [9, 0, 0]), ("+", [9, 0, 0]), ("&", [9, 0, 0]), ("!=", [9, 9, 9]),
    (">=", [9, 9, 10]), ("&&", [10, 0, 0])]),
  ("<=", "not", [
    ("/", [9, 0, 1]), ("<<", [9, 0, 0]), ("|", [9, 0, 0]), ("<=", [9, 9, 9]), ("not in", [9, 0, 11]), ("||", [9, 0, 1]), ("%", [9, 0, 1]),
    (">>", [9, 0, 0]), ("==", [10, 9, 10]), (">", [9, 9, 9]), ("and", [9, 0, 0]), ("**", [9, 0, 0]), ("+", [9, 0, 0]), ("&", [9, 0, 0]),
    ("!=", [10, 9, 9]), (">=", [9, 9, 10]), ("&&", [9, 0, 0]), ("*", [9, 0, 0]), ("-", [9, 0, 0]), ("^", [9, 0, 0]), ("<", [9, 9, 10]),
    ("in", [9, 0, 11]), ("or", [9, 0, 1])]),
  (">", "not", [
    ("%", [9, 0, 1]), (">>", [9, 0, 0]), ("==", [10, 9, 10]), (">", [9, 0, 0]), ("**", [9, 0, 0]), ("+", [9, 0, 0]), ("&", [9, 0, 0]),
    ("!=", [10, 9, 9]), (">=", [10, 9, 10]), ("*", [9, 0, 0]), ("-", [9, 0, 0]), ("^", [9, 0, 0]), ("<", [10, 9, 9]), ("in", [9, 0, 13]),
    ("or", [10, 0, 1]), ("/", [9, 0, 1]), ("<<", [9, 0, 0]), ("|", [9, 0, 0]), ("<=", [10, 9, 9]), ("not in", [9, 0, 13]),
    ("||", [10, 0, 1])]),
  (">=", "not", [
    ("**", [9, 0, 0]), ("+", [9, 0, 0]), ("&", [9, 0, 0]), ("!=", [9, 9, 9]), (">=", [9, 0, 0]), ("&&", [9, 0, 0]), ("*", [9, 0, 0]),
    ("-", [9, 0, 0]), ("^", [9, 0, 0]), ("<", [9, 9, 9]), ("in", [9, 0, 11]), ("/", [9, 0, 1]), ("<<", [9, 0, 0]), ("|", [9, 0, 0]),
    ("<=", [9, 9, 10]), ("not in", [9, 0, 12]), ("%", [9, 0, 1]), (">>", [9, 0, 0]), ("==", [9, 9, 10]), (">", [9, 9, 9]),
    ("and", [9, 0, 0])]),
  ("**", "-", [
    ("%", [0, 0, 1]), (">>", [0, 0, 1]), ("==", [0, 0, 0]), (">", [0, 0, 0]), ("and", [0, 0, 0]), ("**", [0, 0, 0]), ("+", [0, 0, 1]),
    ("&", [0, 0, 0]), ("!=", [0, 0, 0]), (">=", [0, 0, 0]), ("&&", [0, 0, 0]), ("*", [0, 0, 0]), ("-", [0, 0, 2]), ("^", [0, 0, 1]),
    ("<", [0, 0, 0]), ("in", [0, 0, 11]), ("or", [0, 0, 0]), ("/", [0, 0, 2]), ("<<", [0, 0, 1]), ("|", [0, 0, 1]), ("<=", [0, 0, 0]),
    ("not in", [0, 0, 11]), ("||", [0, 0, 0])])]

/-! ## The ranks that the answers show -/

/-- The smaller one binds tighter. A sign that stands both between two values and before one has two. -/
def Op.rank : Op → Nat
  | .is _ | .isNot _ => 3
  | .before sign => if sign = "not" ∨ sign = "!" then 14 else 5
  | .if_ | .else_ => 17
  | .as _ => 18
  | .between sign =>
    if sign = "**" then 4 else if sign ∈ ["*", "/", "%"] then 6 else if sign ∈ ["+", "-"] then 7 else if sign ∈ ["<<", ">>"] then 8
    else if sign = "&" then 9 else if sign = "^" then 10 else if sign = "|" then 11 else if sign ∈ ["in", "not in"] then 13
    else if sign ∈ ["and", "&&"] then 15 else if sign ∈ ["or", "||"] then 16 else 12

/-- Of two with the same rank the first one is applied first, but for `a if b else c if d else e`. -/
def firstFirst (first second : Op) : Bool :=
  first.rank < second.rank || (first.rank == second.rank && first != .else_)

def besideAnswer (row : Beside) : String :=
  String.join (row.2.map fun (second, _) => if firstFirst row.1 second then "1" else "2")

/-- Each two operators, a script for each first one. -/
asked EachTwo : (row ∈ beside.zipIdx) (.script (20000 + row.2)
    (whichScript (row.1.2.map fun (second, values) => lineOf (groupings row.1.1 second) values))) => besideAnswer row.1

/-- What stands behind `before` belongs to it as far as it binds as tight, whatever the operator before it is. -/
def thirdAnswer (row : String × String × List (String × List Nat)) : String :=
  String.join (row.2.2.map fun (second, _) => if (Op.between second).rank ≤ (Op.before row.2.1).rank then "2" else "1")

/-- An operator that binds looser than the one before it, at the begin of an operand of that one. -/
asked InOperand : (row ∈ third.zipIdx) (.script (20100 + row.2)
    (whichScript (row.1.2.2.map fun (second, values) =>
      lineOf (prefixed row.1.1 row.1.2.1 second ((Op.between row.1.1).rank ≤ (Op.between second).rank)) values))) => thirdAnswer row.1

/-! ## Forms beside the table -/

/-- Neither the condition nor the last part of `a if c else b` takes an `as`. -/
asked ConditionNoAs : "static func f(): return 1 if true as bool else 2\n" => "refused"
/-- What `as` gives can be the value of `a if c else b`. -/
asked CastThenChoice : "static func f(): return 1 as bool if true else 2\n" => "true"
asked CastThenCast : "static func f(): return 5 as float as int\n" => "5"
asked CastThenIs : "static func f(): return 5 as float is float\n" => "true"
asked CastThenOperator : "static func f(): return 5 as int + 1\n" => "6"
asked ChoiceInCondition : "static func f(): return 1 if true if false else true else 2\n" => "1"
/-- A minus that touches a digit is a part of the number, also behind another number and an operator. -/
asked MinusOfNumber : "static func f(): return [-2 ** 2, - 2 ** 2, 2.0 ** -1 ** 2]\n" => "[4, -4, 0.25]"
asked MinusOfVariable : "static func f():\n\tvar x := 2\n\tvar y := 1\n\treturn [-x ** 2, 2.0 ** -y ** 2]\n" => "[-4, 0.5]"
asked PowerFromLeft : "static func f(): return 2 ** 3 ** 2\n" => "64"
asked AwaitTakesLinks : "class A:\n\tsignal done\nfunc g(a: A):\n\treturn await a.done\n" => "compiles"
asked AwaitBeforeOperator : "static func f():\n\treturn [await 2 ** 2, await not false, - await 3, await await 4]\n" => "[4, true, -3, 4]"
/-- What follows a type is read as a part of it. -/
asked TypeTakesPoint : "static func f(): return 1 as int.x\n" => "refused"
asked CastNotCalled : "class A:\n\tpass\nstatic func f(): return A.new() as A()\n" => "refused"

end Basis
