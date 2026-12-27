import Front.Check.Lookup

/- What the lookups of `Front.Check.Lookup` find. -/

namespace Check.Builtin.LookupSample
open Types Front SyntaxKinds

def finds (es : List Entry) (result : Ty) (at_ : List Ty) : Bool :=
  es.any fun e => e.result at_ == result && e.least ≤ 1

#guard finds (methods (.array (.builtin .int)) Word.append) .void [.builtin .int]
#guard finds (methods (.option (.builtin .int)) Word.unwrap) (.builtin .int) [.builtin .int]
#guard (methods (.option (.builtin .int)) Word.flatten).isEmpty
#guard (methods (.option (.option (.builtin .int))) Word.flatten).length == 1
#guard (methods (.array .variant) Word.reduce).length == 2
#guard (methods (.builtin .packedStringArray) Word.append).length == 1
#guard (methods (.builtin .int) Word.append).isEmpty
#guard (methods (.array .variant) Word.keys).isEmpty
#guard (called Word.len 1).length == 13
#guard (called Word.append 1).isEmpty
#guard isFunction Word.len && !isFunction Word.Some && isHidden Word.Some && !isHidden Word.append
def binaryOf (op : BinaryOp) (l r : Ty) : List Entry := binary op { type := l } { type := r }
#guard ((binaryOf .add int float).map (·.result [])) == [float]
#guard ((binaryOf .add int int).map (·.result [])) == [int]
#guard ((binaryOf .greaterEqual float int).map (·.result [])) == [bool]
#guard ((binaryOf .add string (.builtin .stringName)).map (·.result [])) == [string]
#guard (binaryOf .add bool int).isEmpty && (binaryOf .equal bool int).isEmpty
#guard ((binaryOf .notIn int (.array int)).map (·.asks)) == [[.equals 0 1]]
#guard (binary .add { type := .enum_ (.engine none 0) [], plain := true } { type := float }).map (·.result []) == [float]
/-- Whether a call with `n` values passes the count, and whether there is code for it. -/
def onValues (es : List Entry) (n : Nat) : Bool × Bool :=
  (es.any (·.least ≤ n), es.any fun e => (e.form ([int, string, .variant].take n) n).isSome)
#guard [Word.print, Word.printt, Word.prints, Word.print_debug].all fun w => (List.range 4).all fun n => onValues (called w n) n == (true, true)
#guard (List.range 4).all fun n => onValues (called Word.str n) n == (n != 0, n != 0)
#guard (called Word.min 3).all fun e => (e.form [] 3).isSome && (e.form [] 1).isNone
#guard (methods (.array (.builtin .int)) 0xFFFFFFFF).isEmpty

end Check.Builtin.LookupSample
