module

public import Front.Check.Program.Project

public section

namespace Front.Check.Program.Loads
open Types Out

abbrev Requests := List (Place × String)

private def text? {Γ ts : List Ty} : Check.Forms Γ ts → Option String
  | .cons (.text text _) .nil => some text
  | _ => none

mutual

/-- Use the resolved paths of the selected operations (§6.6.3). An alias for a type has none. -/
def form {Γ : List Ty} {t : Ty} : Check.Form Γ t → List String
  | .arg .. | .initial .. | .closedEnum .. | .int _ | .bool _ | .float _ | .text .. | .unit => []
  | .row r es => (if r.name == `resource.preloaded then (text? es).toList else []) ++ forms es
  | .call f es => form f ++ forms es
  | .case e _ arms => form e ++ formArms arms
  | .seq a b | .keep a b => form a ++ form b
  | .scope a => form a
  | .loop start more next result => forms start ++ form more ++ forms next ++ form result
  | .on es f => forms es ++ form f
  | .number e | .openEnum e => form e

def forms {Γ ts : List Ty} : Check.Forms Γ ts → List String
  | .nil => []
  | .cons e es => form e ++ forms es

def formArms {Γ : List Ty} {tags : List (String × List Ty)} {t : Ty} : Check.FormArms Γ tags t → List String
  | .nil => []
  | .cons e more => form e ++ formArms more
  | .raise _ more => formArms more
  | .raiseWith _ text more => form text ++ formArms more

end

mutual

def exp : Exp → Requests
  | .const .. | .var .. | .self .. | .function _ none .. => []
  | .op at_ op es => (form op.form).eraseDups.map (at_, ·) ++ exprs es
  | .filled _ _ es => exprs es
  | .read _ x _ => cell x
  | .function _ (some on) .. | .signal _ on .. => recv on
  | .closure _ _ es => exprs es
  | .call _ to es => target to ++ exprs es
  | .new _ _ es xs _ => exprs es ++ given xs
  | .pick c a b .. => exp c ++ exp a ++ exp b
  | .shown _ e | .started _ _ _ e | .shared _ _ e => exp e
  | .after a b => exp a ++ exp b
  | .try_ at_ e _ exit _ => exp e ++ (form exit.form).eraseDups.map (at_, ·)

def recv : Recv → Requests
  | .self => []
  | .on e => exp e

def cell : Cell → Requests
  | .of on _ => recv on
  | .static _ | .autoload _ | .singleton _ => []

def target : Target → Requests
  | .dispatch on .. | .chosen on .. | .structMethod _ (some on) => recv on
  | .static .. | .super .. | .structMethod _ none => []

def exprs : List Exp → Requests
  | [] => []
  | x :: xs => exp x ++ exprs xs

def given : List Given → Requests
  | [] => []
  | .mk _ _ e :: xs => exp e ++ given xs

end

def trial : TrialStep → Requests
  | .test e | .bind _ e _ | .split e .. => exp e

mutual

def stm : Stm → Requests
  | .run e | .bind _ e | .set _ e | .return_ (some e) => exp e
  | .store _ to e => exp e ++ cell to
  | .block ss => stms ss
  | .scope head body => head.flatMap (exp ·.2) ++ stms body
  | .while_ c _ body => exp c ++ stms body
  | .if_ c _ a b => exp c ++ stms a ++ stms b
  | .match_ _ e bs => exp e ++ arms bs
  | .break_ | .continue_ | .return_ none => []

def stms : List Stm → Requests
  | [] => []
  | s :: ss => stm s ++ stms ss

def arms : List (MatchArm Stm) → Requests
  | [] => []
  | a :: more =>
    a.trials.flatMap (·.flatMap trial) ++ stms a.setup ++ a.guard.toList.flatMap (exp ·.1) ++ (if a.off then [] else stms a.body) ++
      (if a.full then [] else arms more)

end

def body (b : BodyResult) : Requests :=
  let own := match b.code with | .value e => exp e | .block _ ss => stms ss
  own ++ b.closures.flatMap (·.bodies.flatMap stms)

def file : Scene.Target → Option UInt32
  | .script d => some d.file
  | .file n => some n
  | _ => none

/-- Loading an instance or an attached script waits for the external resource. A placeholder
and a bare entry in the external table do not establish that wait (Godot 6b1d992,
scene/resources/resource_format_text.cpp:127-165,237-241). -/
def mounts (w : Scene.Scenes) (s : Scene.Source) : List UInt32 :=
  let external (id : String) := (s.externals.get? id).bind file
  let script : Scene.Value → Option UInt32
    | .ext id => external id
    | .file path => file (w.paths.find s.path path)
    | _ => none
  let nodes := s.layer.nodes.flatMap fun n =>
    (n.inst.bind external).toList ++ (match n.script with | .set v => (script v).toList | _ => [])
  let subs := (s.layer.subs ++ s.layer.own.toList).filterMap fun sub =>
    (Scene.find? sub.props "script").bind fun p => script p.value
  (nodes ++ subs).eraseDups

abbrev Graph := Std.HashMap UInt32 (List UInt32)

/-- A path from the requested file back to the script. Each file enters the work list at most once. -/
def back (edges : Graph) (goal : UInt32) : Nat → List (UInt32 × List UInt32) → List UInt32 → Option (List UInt32)
  | 0, _, _ | _, [], _ => none
  | n + 1, (f, via) :: rest, seen =>
    if f == goal then some via.reverse else
    let next := (edges.getD f []).filter (!seen.contains ·)
    back edges goal n (next.map (·, f :: via) ++ rest) (next ++ seen)

def cycles (p : Whole) (files : List (File × List BodyResult)) : UInt32 → List Problem :=
  match p.world with
  | none => fun _ => []
  | some w =>
    let asks : List (UInt32 × List (Place × UInt32) × List UInt32) := files.map fun (f, bs) =>
      let requests := (bs.flatMap Loads.body).filterMap fun (req : Place × String) =>
        let (at_, path) := req
        (file (w.paths.find "" path)).map (at_, ·)
      let base := match f.cls.parent with
        | some (.script d) => if d.path == 0 && d.file != f.id then [d.file] else []
        | _ => []
      (f.id, requests, base)
    let edges : Graph := w.sources.fold (fun all n s => all.insert n (mounts w s)) {}
    let edges := asks.foldl (init := edges) fun all (i, rs, base) => all.insert i ((rs.map (·.2) ++ base).eraseDups)
    let uses : Std.HashMap UInt32 (List (Place × UInt32)) := .ofList (asks.map fun (i, rs, _) => (i, rs))
    fun i => (uses.getD i []).filterMap fun (at_, target) => do
      let route ← back edges i (w.paths.scripts.size + w.paths.others.size) [(target, [])] [target]
      return p.problem ⟨.cycle ((i :: route).map Item.loaded), .code at_, []⟩

end Front.Check.Program.Loads
