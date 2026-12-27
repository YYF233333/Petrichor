import Front.Check.Program.Notes

namespace Front.Check.Program
open Out

/-- `warnings` has the name of each issue that is no error. -/
theorem warnings_all (i : Issue) (h : i.severity ≠ .error) : warnings.contains i.code := by
  cases i <;> first | exact absurd rfl h | simp [warnings, Issue.code]

end Front.Check.Program
