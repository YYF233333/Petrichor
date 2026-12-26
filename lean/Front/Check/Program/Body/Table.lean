import Front.Check.Program.Body.Sequence

/- Operations on typed dictionaries (§4.5.1). A lookup by key uses the
table relation. A lookup by value uses the same comparison as an array. -/

namespace Check.Builtin.Container
open Types

variable {Γ : List Ty} {k v : Ty}

def containsKey (d : Form Γ (.dict k v)) (key : Form Γ k) : Form Γ bool :=
  .case (of2 (Library.dict_key k v) d key) .option (.cons (.bool false) (.cons (.bool true) .nil))

def hasAll (k v : Ty) : Form [.dict k v, .array k] bool :=
  let i : Form [.dict k v, .array k, int] int := .arg 2
  let more := lt i (of1 (Library.array_size k) (.arg 1))
  let hit := containsKey (v := v) (.arg 0) (of2 (arrayRead k) (.arg 1) i)
  .loop (.cons (.int 0) .nil) (choose more hit (.bool false)) (.cons (add i (.int 1)) .nil) (negated more)

def findKey (k v s : Ty) : Form [.dict k v, s] (.option k) :=
  let index : Form [.dict k v, s] int := .on
    (.cons (of1 (Library.dict_values k v) (.arg 0)) (.cons (.arg 1) (.cons (.int 0) .nil)))
    (find (array v) s false)
  .scope <| .keep index <| choose (lt (.arg 2) (.int 0)) (.row makeNone .nil)
    (of1 makeSome (of2 (arrayRead k) (of1 (Library.dict_keys k v) (.arg 0)) (.arg 2)))

/-- Both the receiver and the explicit default, if given, have already
been evaluated. The dictionary can be read-only on a hit. -/
def getOrPut (k v : Ty) : Form [.dict k v, k, v] v :=
  .case (of2 (Library.dict_value k v) (.arg 0) (.arg 1)) .option
    (.cons (.seq (dictPut (k := k) (v := v) (.arg 0) (.arg 1) (.arg 2)) (.arg 2)) (.cons (.arg 3) .nil))

/-- Make an implicit default only on a miss. Look up the key again after
the default expression, before committing the new entry. -/
def getOrAdd (k v : Ty) : Form [.dict k v, k] v :=
  .case (of2 (Library.dict_value k v) (.arg 0) (.arg 1)) .option
    (.cons (.on (.cons (.arg 0) (.cons (.arg 1) (.cons (.row (Library.value_default v) .nil) .nil)))
      (getOrPut k v)) (.cons (.arg 2) .nil))

def commitTable (a b : Form Γ (.dict k v)) : Form Γ .void :=
  .scope (.seq (of2 (Library.dict_swap_all k v) a b) .unit)

/-- The source and destination have the same key and value types. Build
on a private copy in source order, including when both names refer to
the same dictionary. -/
def merge (k v : Ty) : Form [.dict k v, .dict k v, bool] .void :=
  let d := TyN.dict k v
  let i : Form [d, d, bool, d, .array k, int] int := .arg 5
  let more := lt i (of1 (Library.array_size k) (.arg 4))
  let key := of2 (arrayRead k) (.arg 4) i
  let put : Form [d, d, bool, d, .array k, int, k] .void :=
    dictPut (k := k) (v := v) (.arg 3) (.arg 6) (dictAt (k := k) (v := v) (.arg 1) (.arg 6))
  let skip : Form [d, d, bool, d, .array k, int, k] bool :=
    choose (.arg 2) (.bool false) (containsKey (k := k) (v := v) (.arg 3) (.arg 6))
  let entry := Form.keep key (choose skip .unit put)
  require (of1 (Library.dict_writable k v) (.arg 0)) "ReadOnly" <| .scope <|
    .keep (of1 (Library.dict_duplicate k v) (.arg 0)) <|
    .keep (of1 (Library.dict_keys k v) (.arg 1)) <|
    .seq (traverse (.int 0) more (add i (.int 1)) entry) (commitTable (.arg 0) (.arg 3))

end Check.Builtin.Container
