module

public import Front.Build.Emit.Class

/-
The program of a file in Core-E, from its classes and what their bodies do: `Emit.file`.

- `Rows` has the types and the rows of Σ, by the declarations.
- `Value` has the operations that the checker has chosen, on values.
- `Object` has what a step is about, and how a call gets into an entry.
- `Code` has expressions and statements.
- `Class` has the entries.

`Front.Build.Link` puts the files together, lowers them and has them checked.
-/
