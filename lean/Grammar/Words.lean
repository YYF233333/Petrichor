/-
The words of a source file: spec 01 §1.1 item 2 and §1.3.

Each rule is about the characters in front of it. It gives the word that they
begin with and how many of them belong to it. `[1.3.2c]` names the clause that a
definition states, by the address that tests/cases/index.py gives it.
-/
module

public import Front.Syntax
public import Grammar.Letters

public section

namespace Grammar
open Syntax (Literal)

inductive Token where
  /-- An identifier or a reserved word. Which of the two it is depends on where it
  stands ([1.3.1b], [1.3.1d]). -/
  | word (text : String)
  /-- A number or a text. The literals that are words (`true`, `null`) are a `word`. -/
  | literal (value : Literal)
  /-- One of `signs`. -/
  | sign (text : String)
  /-- What stands behind the last word of a file. -/
  | end_
  /-- The end of a line where it counts. No rule here gives one: that a line ends
  depends on what is open around it (Grammar.Lines). -/
  | newline
  deriving DecidableEq, Inhabited

/-- How a word or a sign is written. -/
def Token.text? : Token → Option String
  | .word text | .sign text => some text
  | _ => none

/-- What a rule finds: a value and how many characters it takes, or the clause that
they go against and what is wrong. -/
abbrev Found (α : Type) : Type := Except (String × String) (α × Nat)

/-! ## Names -/

/-- Whether a character stands in a table of Grammar.Letters. -/
def among (c : Char) (letters : Array (UInt32 × UInt32)) : Bool :=
  letters.any fun (first, last) => first ≤ c.val && c.val ≤ last

/-- [1.3.1a] -/
def beginsName (c : Char) : Bool :=
  if c.val < 128 then c.isAlpha || c == '_' else among c starts

/-- [1.3.1a] -/
def continuesName (c : Char) : Bool :=
  if c.val < 128 then c.isAlphanum || c == '_' else among c continues

/-- [1.3.1b] The words that are no identifier. -/
def reserved : List String := [
  "and", "as", "assert", "await", "break", "breakpoint",
  "class", "class_name", "const", "continue", "elif", "else",
  "enum", "extends", "false", "for", "func", "if",
  "in", "is", "not", "null", "or", "pass",
  "return", "self", "signal", "static", "super", "true",
  "var", "while"]

/-! ## Signs -/

/-- [1.3.3a], [1.3.3b] -/
def signs : List String := [
  "...", "..", "**=", "<<=", ">>=", "**", "<<", ">>", ":=", "->",
  "==", "!=", "<=", ">=", "+=", "-=", "*=", "/=", "%=", "&=",
  "^=", "|=", "&&", "||",
  "(", ")", "[", "]", "{", "}", ",", ";", ":", ".", "@", "$", "?", "!", "~",
  "+", "-", "*", "/", "%", "&", "^", "|", "=", "<", ">"]

/-- [1.3] The longest one that the characters begin with. -/
def longestSign (cs : List Char) : Option String :=
  signs.foldl (init := none) fun best sign =>
    if sign.toList.isPrefixOf cs && best.all (·.length < sign.length) then some sign else best

/-! ## Numbers -/

/-- The value of a digit in a base up to 16. -/
def digit? (base : Nat) (c : Char) : Option Nat :=
  ("0123456789abcdef".toList.idxOf? c.toLower).filter (· < base)

structure Digits where
  value : Nat := 0
  /-- How many digits there are. -/
  count : Nat := 0
  /-- How many characters, with each `_`. -/
  size : Nat := 0

/-- [1.3.2c] Digits, each with one `_` behind it where it is written. -/
def digits (base : Nat) : List Char → (got : Digits := {}) → Digits
  | c :: '_' :: cs, got => match digit? base c with
    | some d => digits base cs ⟨got.value * base + d, got.count + 1, got.size + 2⟩
    | none => got
  | c :: cs, got => match digit? base c with
    | some d => digits base cs ⟨got.value * base + d, got.count + 1, got.size + 1⟩
    | none => got
  | [], got => got

/-- [1.3.2f], [1.3.2f1] The number `token`, if nothing touches its end that cannot: a letter or a
digit, and, unless `dot`, a point. `cs` stands behind it. -/
def number (token : Token) (size : Nat) (dot : Bool) (cs : List Char) : Found Token :=
  match cs with
  | '.' :: _ => if dot then .ok (token, size) else .error ("1.3.2f1", "a point touches the number")
  | c :: _ => if continuesName c then .error ("1.3.2f", "a letter or a digit touches the number") else .ok (token, size)
  | [] => .ok (token, size)

/-- [1.3.2c] What a whole number is by its value. Only a `-` can make an `int` of `2^63`. -/
def whole (value : Nat) : Except (String × String) Token :=
  if value < 2 ^ 63 then .ok (.literal (.int value.toUInt64.toInt64))
  else if value = 2 ^ 63 then .ok (.literal .twoTo63)
  else .error ("1.3.2c", "more than 2^63 - 1")

/-- [1.3.2c] Behind `0x` or `0b`: a whole number of base 16 or 2. -/
def based (base : Nat) (cs : List Char) : Found Token :=
  let got := digits base cs
  if got.count = 0 then .error ("1.3.2c", "no digit behind the prefix")
  else (whole got.value).bind fun token => number token (2 + got.size) false (cs.drop got.size)

/-- [1.3.2d] The binary64 nearest to `value * 10 ^ ten`, of two that are as near the
even one, and `INF` from halfway behind the largest one on. Its bits. -/
def nearest (value : Nat) (ten : Int) : UInt64 :=
  let infinity : Nat := 0x7FF * 2 ^ 52
  -- The number lies between 10 ^ (size - 1) and 10 ^ size.
  let size := (Nat.toDigits 10 value).length + ten
  if value = 0 ∨ size < -330 then 0
  else if size > 310 then infinity.toUInt64
  else
    -- It is above / below, between 2 ^ (two - 1) and 2 ^ (two + 1).
    let above := value * 10 ^ ten.toNat
    let below := 10 ^ (-ten).toNat
    let two : Int := (above.log2 : Int) - below.log2
    /- It in units of 2 ^ unit, rounded. -/
    let round (unit : Int) : Nat :=
      let above := above * 2 ^ (-unit).toNat
      let below := below * 2 ^ unit.toNat
      let whole := above / below
      let rest := 2 * (above % below)
      if rest > below ∨ (rest = below ∧ whole % 2 = 1) then whole + 1 else whole
    -- 53 bits, or fewer near zero, where the unit grows no smaller.
    let unit := max (two - 53) (-1074)
    let unit := if round unit ≥ 2 ^ 53 then unit + 1 else unit
    -- The exponent stands above the 52 last bits, and the first of the 53 adds one to it.
    min infinity ((unit + 1074).toNat * 2 ^ 52 + round unit) |>.toUInt64

/-- [1.3.2d] `e` or `E`, a sign where it is written, and digits: the exponent and how
many characters it takes. -/
def exponent? : List Char → Option (Int × Nat)
  | e :: cs =>
    if e != 'e' && e != 'E' then none else
    let (sign, cs, size) : Int × List Char × Nat := match cs with
      | '+' :: cs => (1, cs, 2)
      | '-' :: cs => (-1, cs, 2)
      | cs => (1, cs, 1)
    let got := digits 10 cs
    if got.count = 0 then none else some (sign * got.value, size + got.size)
  | [] => none

/-- A number of base ten. -/
def decimal (cs : List Char) : Found Token :=
  let first := digits 10 cs
  let cs := cs.drop first.size
  -- [1.3.2f] Two points behind a number are a sign of their own.
  let (point, part) : Nat × Digits := match cs with
    | '.' :: '.' :: _ => (0, {})
    | '.' :: cs => (1, digits 10 cs)
    | _ => (0, {})
  let cs := cs.drop (point + part.size)
  let size := first.size + point + part.size
  match exponent? cs, point with
  | none, 0 => (whole first.value).bind fun token => number token size true cs
  | tail, _ =>
    -- [1.3.2d], [1.3.2f1], [1.3.2f2]
    let (ten, more) : Int × Nat := match tail with
      | some found => found
      | none => (0, 0)
    let value := nearest (first.value * 10 ^ part.count + part.value) (ten - part.count)
    number (.literal (.float value)) (size + more) (point = 0) (cs.drop more)

/-! ## Texts -/

/-- [1.3.2e] What a text is by its prefix. -/
inductive Kind where
  | string | stringName | nodePath | raw

/-- [1.3.2e] -/
def Kind.literal (value : String) : Kind → Literal
  | .string | .raw => .string value
  | .stringName => .stringName value
  | .nodePath => .nodePath value

/-- [1.3.2g1] What a letter behind `\` stands for. -/
def escapes : List (Char × Char) := [
  ('a', '\x07'), ('b', '\x08'), ('f', '\x0C'), ('n', '\n'), ('r', '\r'), ('t', '\t'), ('v', '\x0B'),
  ('\\', '\\'), ('"', '"'), ('\'', '\'')]

/-- [1.3.2e] The characters that turn the direction of a text. Only an escape can stand for one. -/
def turnsDirection (c : Char) : Bool :=
  let n := c.toNat
  n = 0x200E || n = 0x200F || (0x202A ≤ n && n ≤ 0x202E) || (0x2066 ≤ n && n ≤ 0x2069)

/-- [1.3.2g1] `u` and four digits, or `U` and six: the number, and how many characters. -/
def numbered? : List Char → Option (Nat × Nat)
  | 'u' :: cs => read 4 cs
  | 'U' :: cs => read 6 cs
  | _ => none
where
  read (size : Nat) (cs : List Char) : Option (Nat × Nat) := do
    let ds ← (cs.take size).mapM (digit? 16)
    if ds.length = size then return (ds.foldl (· * 16 + ·) 0, 1 + size) else none

/-- [1.3.2g1] What the characters behind a `\` stand for, and how many they are. Two
halves of a character in UTF-16 stand for it together. No text of Godot has a 0. -/
def escape? (cs : List Char) : Option (List Char × Nat) :=
  match cs with
  | '\n' :: _ => some ([], 1)
  | '\r' :: '\n' :: _ => some ([], 1)
  | c :: _ => match escapes.lookup c, numbered? cs with
    | some value, _ => some ([value], 1)
    | none, none => none
    | none, some (high, size) =>
      if 0xD800 ≤ high ∧ high < 0xDC00 then
        match cs.drop size with
        | '\\' :: more => match numbered? more with
          | some (low, size') =>
            if 0xDC00 ≤ low ∧ low < 0xE000 then
              some ([.ofNat (0x10000 + high % 0x400 * 0x400 + low % 0x400)], size + 1 + size')
            else none
          | none => none
        | _ => none
      else if high.isValidChar ∧ high ≠ 0 then some ([.ofNat high], size)
      else none
  | [] => none

/-- [1.3.2e], [1.3.2g] The value of a text up to its last quotes, `quotes`, and its size with
them. `skip` counts the characters in front that a `\` has already spoken for. -/
def textBody (raw : Bool) (quotes : List Char) : List Char → (skip size : Nat) → (value : List Char) → Found String
  | [], _, _, _ => .error ("1.3.3", "a text that does not end")
  | _ :: cs, skip + 1, size, value => textBody raw quotes cs skip (size + 1) value
  | c :: cs, 0, size, value =>
    if quotes.isPrefixOf (c :: cs) then .ok (String.ofList value.reverse, size + quotes.length)
    else if turnsDirection c then .error ("1.3.2e", "a character that turns the direction of the text")
    else if c != '\\' then textBody raw quotes cs 0 (size + 1) (c :: value)
    else if raw then match cs with
      -- [1.3.2g2] It stays in the value, and so does a quote or another `\` behind it.
      | next :: _ =>
        if next == '\\' || quotes.head? == some next then textBody raw quotes cs 1 (size + 1) (next :: c :: value)
        else textBody raw quotes cs 0 (size + 1) (c :: value)
      | [] => .error ("1.3.3", "a text that does not end")
    else match escape? cs with
      | some (chars, skip) => textBody raw quotes cs skip (size + 1) (chars.reverse ++ value)
      | none => .error ("1.3.2g1", "no such escape, half a character, or 0")

/-- [1.3.2e] A text from its first quote on, which is `quote`; `cs` stands behind it. -/
def quoted (kind : Kind) (quote : Char) (cs : List Char) : Found Token :=
  let three := [quote, quote].isPrefixOf cs
  let quotes := if three then [quote, quote, quote] else [quote]
  (textBody (kind matches .raw) quotes (if three then cs.drop 2 else cs) 0 quotes.length []).map
    fun (value, size) => (.literal (kind.literal value), size)

/-! ## The word at a place -/

def isQuote (c : Char) : Bool := c == '"' || c == '\''

/-- [1.3], [1.3.3] The longest word that the characters begin with. -/
def word (cs : List Char) : Found Token :=
  match cs with
  -- [1.3.2e], [1.3.2h] A prefix touches the quote.
  | '&' :: '"' :: cs => prefixed .stringName '"' cs
  | '&' :: '\'' :: cs => prefixed .stringName '\'' cs
  | '^' :: '"' :: cs => prefixed .nodePath '"' cs
  | '^' :: '\'' :: cs => prefixed .nodePath '\'' cs
  | 'r' :: '"' :: cs => prefixed .raw '"' cs
  | 'r' :: '\'' :: cs => prefixed .raw '\'' cs
  | '0' :: 'x' :: cs | '0' :: 'X' :: cs => based 16 cs
  | '0' :: 'b' :: cs | '0' :: 'B' :: cs => based 2 cs
  | c :: more =>
    if isQuote c then quoted .string c more
    else if c.isDigit || (c == '.' && more.head?.any Char.isDigit) then decimal cs
    else if beginsName c then
      let name := cs.takeWhile continuesName
      .ok (.word (String.ofList name), name.length)
    else match longestSign cs with
      | some sign => .ok (.sign sign, sign.length)
      | none => .error ("1.3.3", "a character that begins no word")
  | [] => .ok (.end_, 0)
where
  prefixed (kind : Kind) (quote : Char) (cs : List Char) : Found Token :=
    (quoted kind quote cs).map fun (token, size) => (token, 1 + size)

end Grammar
