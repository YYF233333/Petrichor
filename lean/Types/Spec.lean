module

public import Types.Spec.Sub
public import Types.Spec.Cap
public import Types.Spec.Assign
public import Types.Spec.Meet
public import Types.Spec.Wf
public import Types.Spec.Conv
public import Types.Spec.Common
public import Types.Spec.Names
public import Types.Spec.Cover
public import Types.Spec.Select

/-
Which rule of docs/spec is stated where. A rule is named by its section and
point; the definitions cite chapter:line.

  §2.1.1, §2.6.2-2  bases, `implements`, ends     ClassEntry, IfaceEntry, Sub, Shaped
  §2.2.2, §2.6.3-2  what may be declared again    Above.again
  §2.2-4            `get = g`, `set = s`          SetterFits, GetterFits
  §2.2-3            table of default values       Hier.asks .default, Hier.enumHasZero
  §2.6.1            the types                     TyN, Builtin
  §2.6.1            where `void` may stand        ShapedTy
  §2.6.1            the root of a scene           RootOk, ArgsMeet
  §2.6.2-1          one type, two spellings       `=` on Ty, Ty.mkFunc, FuncSig.norm_at
  §2.6.2-1, §3.4.3  names of signal parameters    View, TyN.ty, View.mkFunc, Hier.named,
                                                  Hier.awaited
  §2.6.2-2          S ≤ T                         Sub
  §2.6.2-3          S ⊑ T                         Keeps
  §2.6.3-1          one signature for another     FuncSig.Accepts, FuncSig.at, Keeps.func, Shares
  §2.6.3-1          one method for another        Enters, Stands, Replaces, OneEntry
  §2.6.3-2, §6.1.1  the same value at the host   Env.hostKind, Stays
  §2.6.3-2, -3      which method a call runs      callee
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
  §3.1.2            what `T(e)` does              construct (Types/Dec/Construct.lean)
  §3.1.3, table     type of `e as T`              CastsTo
  §3.1.3            what may follow `is`          IsTarget
  §3.1.3-1          object types that exclude     CanMeet, Compatible, BasesMeet, Asks, OneFor
  §3.1.3-1          common bounds                 HasUpper, HasLower
  §3.1.3-3          views of bare containers      Testable, Labels
  §3.2.1            building for a target         Fits
  §3.2.3            common type                   Common, Inside
  §3.5.1            `==`, `<`                     EqNone, Eqable, GoesBare, Orderable
  §3.6.1            capabilities                  Facet, Hier.asks, Needs, Has
  §3.6.2            finite values                 Finite, Satisfies
  §3.8-2, -3        what a `match` covers         Match.Covers, Match.kinds
  §6.1.1, §6.1.2    crossing, shared keys         Hier.asks .native .elem .key, Builtin.hostKey,
                                                  ToHost
  §6.4.1            encoding                      Hier.asks .data, Encodes

Left to the declarations (`Front`), which know where each one is written.

  §2.1.1            a script of another language is no base (02:21). `Hier` does
                    not say which language a script is in; `Front.solveBase`
                    refuses it.
  §2.7.2-1          the types in the members of a class or an interface: of
                    their constraints `WfHier` says nothing, since it covers
                    only what the relations rest on. `Front.Legal` checks them
                    (WfTy, WfEnv).

Left to the checker, which has the names, expressions or control flow that the
rule speaks of. Where a rule rests on a relation from here, it is in brackets.

  §2.1.3            the most specific of several inherited requirements (Fulfils, Sub)
  §2.2-1            unique names
  §2.6.3-2          that an override of a method of the engine fits its caller (Replaces)
  §2.6.3-4          that the member which meets an interface is `pub`: `Fulfils`
                    does not see it (Member.pub)
  §2.7.1-3          looking up the five constraint names
  §2.7.2-2 to -7    where type arguments may be left out, aliases
  §3.1.2            `T.try_from(v)` (Has .data), and constructors with several values
  §3.2.2            types of declarations without an annotation (Common)
  §3.2.4            operands used item by item: the sources come from the operation (Conv, Eqable)
  §3.3              calls, ranking of overloads, `bind`, lambdas (Conv, FuncSig.Accepts, Keeps)
  §3.4.1, .2, .4    `connect`, `await`, `Task.any`, `e?` (Keeps, Conv)
  §3.4.3            which sources a place has (Hier.named). An arm that is missing,
                    as the `Err` of `Ok(left)`, is no source, and not one without
                    names. A place that has its type keeps its own view when a
                    value goes in, and takes no names from it
  §3.5.1            arithmetic, `in`, `%`: tables of operators (Hier.isNumeric, Eqable)
  §3.5.2, §3.5.3    signatures of built-in methods and functions (Has)
  §3.5.4            inferring type arguments
  §3.5.5            write-back: `v.a[0] = 1` asks more of `a` than a read and an
                    assignable element (03:289-290)
  §3.6.2            that the branch being built is finite: `Ok(x)` for an `x`
                    that cannot be built is refused, though `Err(1)` makes the
                    `Result` finite (Finite, on the parts chosen). In a generic
                    body every type parameter counts as finite there; only a type
                    argument for `Default` goes by `Env.builds`, in `Satisfies`
  §3.6.3            constant expressions
  §3.7, §3.8        narrowing, joins, loop heads, patterns (Keeps, CanMeet, Common). The
                    typed patterns become the rows of Match.Covers: a branch with
                    a guard gives none, and constants are split into their cases
  §6.3.1            `@reflect` on a generic method: refused where the host's kind of
                    an argument does not settle its type (Has .native)
  §6.3.1            names open by name against the members of the class that the
                    node really has, and an override that stays open under the
                    native signature of its base (06:80), whatever its own is
  §6.5.1            the leaves of `@export`: a struct unfolds, a container is one
                    leaf (Has .native, on each leaf)
  §6.6.2            types of `get_parent()`, `get_node_or_null("..")` and paths

`Testable` knows only what the labels on a container prove. Where an entry of
the host comes with a contract of its own for the container it gives
(03:51-54), the call has the type of that contract, and nothing is tested.

Left to run time, which has the value: what a conversion yields, whether a
view is granted (§3.1.3-2, -3), checks of values from the host (§6.1.2-1, -2),
the encoded form (§6.4.1). `ConvKind` tells the back end which rule applied.
-/
