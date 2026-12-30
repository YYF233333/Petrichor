import Basis.Determined

namespace Basis.ReadTime

inductive Provider where
  | shared | copy

/-- Where the one read falls among n later evaluations of indices or arguments. -/
abbrev Schedule := Provider → (n : Nat) → Fin (n + 1)

def readAt : Schedule
  | .shared, _ => 0
  | .copy, n => Fin.last n

structure History where
  n : Nat
  mark : Fin (n + 1) → Bool

/-- The mark is an untouched component of the value that is written back. -/
def Observed (r : History → Bool) : Prop := ∀ h, ∃ i, r h = h.mark i

def preserve : Choice History Bool Observed where
  what := "改一个分量，保留下标或实参求值期间对另一个分量的更新。"
  reopen := "有代码要求写回接收者最初的副本，覆盖期间对其他分量的写入。"
  taken h := h.mark (Fin.last h.n)
  other h := h.mark 0
  taken_meets h := ⟨_, rfl⟩
  other_meets h := ⟨_, rfl⟩
  source h :=
    let bit := fun i => if h.mark i then "1" else "0"
    let steps := (List.finRange h.n).map fun i => " + put(" ++ bit i.succ ++ ")"
    "var rows := [Vector2i(0, " ++ bit 0 ++ ")]\nfunc put(y: int) -> int:\n\trows[0].y = y\n\treturn 0\n" ++
    "func f() -> void:\n\trows[0][0" ++ String.join steps ++ "] = 3\n\tprint(rows[0].y)"
  example_ := ⟨1, fun i => decide (i.val = 1)⟩
  apart := by decide
  bears := [`Basis.ReadTime.readAt]

/-- Whichever of two containers is provided as receiver (§4.1.1), the operation acts on that one. -/
def Receiver (r : Schedule) : Prop :=
  ∀ h : History, h.mark (r .shared h.n) = h.mark 0

/-- The base is Receiver (two lines) and preserve. One segment, one read (§4.3.2.2a),
uniform for the same provider and number of steps (A3.6). Only the placement on
successful paths is modeled, not selection, validation, failure, or the write itself. -/
theorem determined : Determined Receiver
    [⟨preserve, fun r h => h.mark (r .copy h.n)⟩] readAt where
  holds := ⟨fun _ => rfl, by
    simp only [List.mem_singleton, forall_eq]
    intro h _
    rfl⟩
  only r shared copy := by
    funext p n
    cases p with
    | shared =>
      have h := shared ⟨n, fun i => decide (i = 0)⟩
      simpa [readAt] using h
    | copy =>
      cases n with
      | zero => omega
      | succ k =>
        let h : History := ⟨k + 1, fun i => decide (i.val = k + 1)⟩
        have e : h.mark (r .copy h.n) = h.mark (Fin.last h.n) :=
          copy _ (.head _) h (by simp [preserve, h])
        apply Fin.ext
        simpa [h, readAt] using e
  needed i hi := by
    obtain rfl : i = 0 := by simpa using hi
    refine ⟨fun _ _ => 0, fun _ => rfl, fun j e at_ ne => ?_, fun same => ?_⟩
    · cases j with
      | zero => exact (ne rfl).elim
      | succ => simp at at_
    · exact absurd (congrFun (congrFun same .copy) 1) (by decide)

end Basis.ReadTime
