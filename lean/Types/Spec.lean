import Types.Spec.Sub
import Types.Spec.Cap
import Types.Spec.Meet
import Types.Spec.Wf
import Types.Spec.Conv
import Types.Spec.Common
import Types.Spec.Names

/-
Which rule of docs/spec is stated where. A rule is named by its section and
point; the definitions cite chapter:line.

  §2.1.1, §2.6.2-2  bases, `implements`, ends     ClassEntry, IfaceEntry, Sub, Shaped
  §2.2-3            table of default values       Hier.asks .default, Hier.enumHasZero
  §2.6.1            the types                     TyN, Builtin
  §2.6.1            where `void` may stand        ShapedTy
  §2.6.1            the root of a scene           ArgsMeet
  §2.6.2-1          one type, two spellings       `=` on Ty, Ty.mkFunc, FuncSig.norm_at
  §2.6.2-1, §3.4.3  names of signal parameters    View, TyN.ty, Ty.named, Hier.awaited
  §2.6.2-2          S ≤ T                         Sub
  §2.6.2-3          S ⊑ T                         Keeps
  §2.6.3-1          one signature for another     FuncSig.Accepts, FuncSig.at, Keeps.func, Replaces
  §2.6.3-4          properties and signals        Fulfils
  §2.7.1-2, -4      constraints                   Bound, Upper, Cap, WfEnv
  §2.7.2-1          number and constraints of     ShapedTy, Satisfies, ArgsMeet, WfTy
                    type arguments
  §2.7.3-1          what an upper bound proves    Sub.param, Bound.Grants
  §2.7.3-1          no bounds that exclude        CanMeet, WfEnv.meet
  §2.7.3-2          a generic body is checked     Ty.subst; Sub.subst, Keeps.subst, Has.subst,
                    once                          finite_subst_iff
  §3.1.1            S ⇒ T and its rule            Conv, ConvKind, Widens, ToHost
  §3.1.2            Variant(e), Array(e), ...     Encodes
  §3.1.3, table     type of `e as T`              CastsTo
  §3.1.3            what may follow `is`          IsTarget
  §3.1.3-1          object types that exclude     CanMeet, Compatible, BasesMeet, Asks, OneFor
  §3.1.3-1          common bounds                 HasUpper, HasLower
  §3.1.3-3          views of bare containers      Testable, Labels
  §3.2.1            building for a target         Fits
  §3.2.3            common type                   Common, Inside
  §3.5.1            `==`, `<`                     EqNone, Eqable, GoesBare, Orderable
  §3.6.1            capabilities                  Facet, Hier.asks, Needs, Has
  §3.6.2            finite values                 Finite
  §6.1.1, §6.1.2    crossing, shared keys         Hier.asks .native .elem .key, Builtin.hostKey,
                                                  ToHost
  §6.4.1            encoding                      Hier.asks .data, Encodes

Left to the checker, which has the names, expressions or control flow that the
rule speaks of. Where a rule rests on a relation from here, it is in brackets.

  §2.1.3            the most specific of several inherited requirements (Fulfils, Sub)
  §2.2-1, -2        unique names, what may be redeclared
  §2.6.3-2, -3      which method overrides which, engine virtuals, `super` (Replaces)
  §2.7.1-3          looking up the five constraint names
  §2.7.2-2 to -7    where type arguments may be left out, aliases
  §3.1.2            `T(e)`, `T.try_from(v)`: tables of constructors (Has .data)
  §3.2.2            types of declarations without an annotation (Common)
  §3.2.4            operands used item by item: the sources come from the operation (Conv, Eqable)
  §3.3              calls, ranking of overloads, `bind`, lambdas (Conv, FuncSig.Accepts, Keeps)
  §3.4.1, .2, .4    `connect`, `await`, `Task.any`, `e?` (Keeps, Conv)
  §3.5.1            arithmetic, `in`, `%`: tables of operators (Hier.isNumeric, Eqable)
  §3.5.2, §3.5.3    signatures of built-in methods and functions (Has)
  §3.5.4            inferring type arguments
  §3.6.3            constant expressions
  §3.7, §3.8        narrowing, joins, loop heads, patterns (Keeps, CanMeet, Common)

Left to run time, which has the value: what a conversion yields, whether a
view is granted (§3.1.3-2, -3), checks of values from the host (§6.1.2-1, -2),
the encoded form (§6.4.1). `ConvKind` tells the back end which rule applied.
-/
