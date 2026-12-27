module

public import Front.Check.Read

public section

/- The writable members that can be set by name at construction (§5.1.2 point 2). -/

namespace Check
open Types CoreK Out
namespace Dest

/-- The member `x` of a new object of the type `t`, whose name stands at `n`, and what goes there. -/
def named (c : Cx) (n : UInt32) (t : View) (x : NameId) : Judge St Setting := do
  let at_ : Place := ⟨c.site.piece, .name n⟩
  let target ← member c.site n t x
  match target with
  | .decl d args =>
    let some e ← decl? d | .stop (.syntax n)
    let some k := e.parent | .stop (.syntax n)
    if e.static then
      -- An object has no such member, so it is told which it has.
      let own ← (← .fact (.members k)).filterMapM fun d => do
        return (← decl? d).bind fun e => if e.kind == .var && !e.static then e.name else none
      .refuse (.namedArg x (some own)) at_
    if e.kind != .var then .refuse (.notWritable .const) at_
    let slot := objectSlot (.outside k d e.getter e.setter (args.map TyN.ty)) ((← decl? k).any (·.kind == .iface))
    return ⟨slot, ← Read.typeAt d .value args⟩
  | .host (.cls _) _ (.prop _ none ..) => .refuse (.notWritable .readonly) at_
  | .host (.cls (.engine k)) name (.prop t (some u) get set i) =>
    return ⟨.prop (← Engine.propertyInfo k name t (some u) get set i), u⟩
  -- Of a script in another language (§7.3.1).
  | .host (.cls _) _ (.prop ..) => Check.unwritten "engine" (c.at_ n)
  | _ => .refuse (.notWritable .const) at_

end Dest

end Check
