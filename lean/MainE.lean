import CoreE.Text
import CoreE.Lower
import CoreE.Trace
import TestKit

open CoreK CoreE TestKit

/-- Fixtures live in `tests/core-e` at the repository root. -/
def fixtureDir : System.FilePath := ".." / "tests" / "core-e"

/-- `lower <file>` prints the Core-K lowering and its admission result. -/
def lowerFile (src : String) : IO UInt32 := do
  match CoreE.parse (← IO.FS.readFile src) with
  | .error e => IO.eprintln s!"{src}: {e}"; return 1
  | .ok p =>
    match lowerChecked p with
    | .error e => IO.println s!"rejected: {e}"; return 1
    | .ok k =>
      IO.println k.print
      match check k with
      | .ok () => IO.println "-- admitted"; return 0
      | .error v => IO.println s!"-- check: {v.show}"; return 1

/-! ## Runs -/

def rel : Input := reply 0 []

def obj (n : UInt64) : Value := .obj n

/-- A reference of a `bound` class: object `n` with binding `b`. -/
def ref (n : UInt64) (b : Nat) : Value := .bound n b

/-- Object 1 with binding 1 of class `cls`; a `script.Kept` is `RefCounted`. -/
def seen (cls : String) : Value := .bound (if cls == "script.Kept" then 0x8000000000000001 else 1) 1 cls

/-- The store of `dispatch.e` before its Enemy is hit. -/
def enemyStore (hp : Int64) (live : Bool := true) : List Slot :=
  let v := seen "script.A.Enemy"
  [(("rt.binding_live.script.Shared.Damageable", [v]), .bool live), (("rt.binding_live.script.A.Enemy", [v]), .bool live),
   (("rt.depth", []), .int 0), (("member.script.A.Enemy.hp", [v]), .int hp)]

/-- Runs `c` in Core-E and in its Core-K lowering with the same host script;
both must give the expected events and exit. -/
def runText (c : RunCase) (text : String) : IO Bool := do
  let path := fixtureDir / c.file
  let .ok p := CoreE.parse text | report false path "does not parse"
  let some eid := p.entries.findIdx? (·.name == c.entry) | report false path s!"no entry {c.entry}"
  let store := storeOf p.sigma c.store
  let (r, tr) := runP p (scripted c.script.toArray) 10000 (startP p eid c.args store)
  let gotE := showRun p.sigma r.top.status tr
  let k := lowerE p
  let (stK, trK) := runK k (scripted c.script.toArray) 10000 (start k eid c.args store)
  let gotK := showRun p.sigma stK.status trK
  if gotE != gotK then return ← report false path s!"{c.entry}: Core-E {gotE}, Core-K {gotK}"
  report (gotE == c.expect) path s!"{c.entry}: {gotE}"

def runBoth (c : RunCase) : IO Bool := do runText c (← IO.FS.readFile (fixtureDir / c.file))

/-- Entries whose lowering runs no check of the named primitive: its
precondition is a fact on literals that holds. -/
def uncheckedCases : List (String × String × String) := [("div.e", "quot7", "divisorOk")]

def unchecked (file entry prim : String) : IO Bool := do
  let path := fixtureDir / file
  let .ok p := CoreE.parse (← IO.FS.readFile path) | report false path "does not parse"
  let some ke := (lowerE p).entries.find? (·.name == entry) | report false path s!"no entry {entry}"
  let used := ke.blocks.any fun b => b.stmts.any fun
    | .check _ _ f => f.pred == prim
    | _ => false
  report (!used) path s!"{entry}: runs {if used then "a" else "no"} {prim} check"

/-- The lowering of every fixture passes Core-K admission (`check`), and its
text, which carries the fixture's names, reads back. -/
def admitted (path : System.FilePath) : IO Bool := do
  let .ok p := CoreE.parse (← IO.FS.readFile path) | report false path "does not parse"
  match lowerChecked p with
  | .error e => report false path s!"rejected by the Core-E check: {e}"
  | .ok k =>
    match check k, CoreK.parse k.print with
    | .error v, _ => report false path v.show
    | _, .error e => report false path s!"the lowered text does not read back: {e}"
    | .ok (), .ok k' =>
      if k'.print == k.print then report true path "lowered and admitted"
      else report false path "the lowered text reads back as another program"

/-- The member slot of `body-counter.e`. -/
def countSlot : String := "member.script.Counter.count"

/-- The binding family of `body-counter.e`'s class. -/
def liveSlot : String := "rt.binding_live.script.Counter"

/-- `body-counter.e`'s runtime slots where binding 1 of object 1 is live, objects 1
and 2 are alive and the call depth is 0. -/
def counterRt : List Slot :=
  [((liveSlot, [ref 1 1]), .bool true), (("rt.object_alive", [obj 1]), .bool true),
   (("rt.object_alive", [obj 2]), .bool true), (("rt.depth", []), .int 0)]

/-- A reference to a `script.Plain` of `body-s09-no-extends.e`, a `RefCounted`. -/
def plain : Value := .bound (0x8000000000000000 ||| 1) 1

/-- A `Pose` of `parts.e`: the parts `at`, `size` and `name`. -/
def pose : Value := .product [item 2, .int 5, item 1]

/-- A `Named` of `slots.e`: the item `n`, at (4, 5). -/
def named (n : UInt64) : Value := .product [item n, .product [.int 4, .int 5]]

/-- A reply that leaves `who` of `slots.e`, its second family, as it was. -/
def keeps (vs : List Value) : Input := .reply 0 vs (({} : Store).insert (1, [item 9]) (named 1))

/-- The member slot of `body-s09-no-extends.e`. -/
def plainSlot : String := "member.script.Plain.count"

/-- A store of `body-counter.e` by its storages' order: the member slot, then the
runtime slots. -/
def counterStore (xs : List Slot) : Store :=
  let idx (n : String) : UInt32 :=
    match n with
    | "member.script.Counter.count" => 0 | "rt.binding_live.script.Counter" => 1 | "rt.object_alive" => 2 | "rt.task_plan" => 3
    | _ => 4
  xs.foldl (init := {}) fun m ((n, loc), v) => m.insert (idx n, loc) v

/-- `xs` with the value at `key` replaced. -/
def setSlot (xs : List Slot) (key : String × List Value) (v : Value) :
    List Slot :=
  xs.filter (·.1 != key) ++ [(key, v)]

/-- A reply that leaves `body-counter.e`'s store as `xs`. -/
def replyC (idx : Nat) (vs : List Value) (xs : List Slot := counterRt) : Input :=
  .reply idx vs (counterStore xs)

/-- `body-counter.e`'s runtime slots after the script left object 1 and came back
(§4.2.2 point 2): binding 1 has ended and binding 2 is live, with the new
instance's count 5 and the old one's 1. -/
def reattached : List Slot :=
  setSlot counterRt (liveSlot, [ref 1 1]) (.bool false) ++
    [((liveSlot, [ref 1 2]), .bool true), ((countSlot, [ref 1 1]), .int 1), ((countSlot, [ref 1 2]), .int 5)]

/-- A store of `deep-wake.e`, whose one storage is `rt.depth`, at call depth `d`. -/
def depthStore (d : Int64) : Store := ({} : Store).insert (0, []) (.int d)

/-- Runs of the fixtures, with the outcome the spec gives (§8.2.1, §4.3.1). -/
def runCases : List RunCase := [
  { file := "merge-move.e", entry := "f", args := [.bool true]
    script := [reply 0 [item 9], reply 0 []]
    expect := "make(1); consume(ref9) => ok(2) gives []" },
  { file := "prims.e", entry := "prims", args := [.int (-7), .int 2, .bool true]
    expect := " => ok(-1, false) gives []" },
  { file := "prims.e", entry := "prims", args := [.int 7, .int 0, .bool false]
    script := [reply 0 [.fault 5]]
    expect := "rt.fail.IntDivByZero(site) => fault(fault5) gives []" },
  { file := "body-counter.e", entry := "script.Counter.step", args := [.ctx .sync 0, ref 1 1, .int 4]
    store := counterRt ++ [((countSlot, [ref 1 1]), .int 5)]
    expect := "load member.script.Counter.count[obj1@1]=Full(5); swap member.script.Counter.count[obj1@1]:4<-Full(5); load member.script.Counter.count[obj1@1]=Full(4) => ok(4) gives []" },
  { file := "body-counter.e", entry := "script.Counter.step", args := [.ctx .sync 0, ref 1 1, .int 4]
    store := counterRt, script := [reply 0 [.fault 3]]
    expect := "load member.script.Counter.count[obj1@1]=Empty; rt.fail.SlotEmpty(site) => fault(fault3) gives []" },
  { file := "body-counter.e", entry := "script.Counter.step", args := [.ctx .sync 0, ref 1 1, .int 4]
    store := setSlot counterRt (liveSlot, [ref 1 1]) (.bool false) ++ [((countSlot, [ref 1 1]), .int 5)]
    script := [reply 0 [.fault 3]]
    expect := "rt.fail.BindingTerminated(site) => fault(fault3) gives []" },
  { file := "body-counter.e", entry := "script.Counter.class.attach", args := [.ctx .sync 0, ref 1 1]
    store := counterRt
    expect := "swap member.script.Counter.count[obj1@1]:0<-Empty => ok() gives []" },
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 1]
    store := counterRt
    script := [replyC 0 [obj 2], replyC 0 [.ticket 5], .resume .unit (counterStore (counterRt ++ [((countSlot, [ref 1 1]), .int 1)])),
      replyC 0 [] (counterRt ++ [((countSlot, [ref 1 1]), .int 1)])]
    expect := "engine.call.Node.get_tree(obj1); load rt.task_plan[#0]=Empty; task.wait_signal.SceneTree.process_frame(obj2); load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty; await ticket5; load rt.task_plan[#0]=Empty; value.drop[Object](obj2); load rt.binding_live.script.Counter[obj1@1]=Full(true); load member.script.Counter.count[obj1@1]=Full(1); swap member.script.Counter.count[obj1@1]:3<-Full(1); load member.script.Counter.count[obj1@1]=Full(3); load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty => ok() gives []" },
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 1]
    store := counterRt, script := [replyC 0 [obj 2], replyC 0 [.ticket 5], .stop (.reason 4) {}]
    expect := "engine.call.Node.get_tree(obj1); load rt.task_plan[#0]=Empty; task.wait_signal.SceneTree.process_frame(obj2); load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty; await ticket5 => stop(reason4) gives []" },
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 1]
    store := setSlot counterRt ("rt.object_alive", [obj 1]) (.bool false), script := [reply 0 [.fault 6]]
    expect := "rt.fail.ObjectFreed(site) => fault(fault6) gives []" },
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 1]
    store := counterRt
    script := [replyC 0 [obj 2] (setSlot counterRt ("rt.object_alive", [obj 2]) (.bool false)), reply 0 [.fault 6]]
    expect := "engine.call.Node.get_tree(obj1); load rt.task_plan[#0]=Empty; rt.fail.SignalSourceGone(site) => fault(fault6) gives []" },
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 1]
    store := counterRt
    script := [replyC 0 [obj 2], replyC 0 [.ticket 5],
      .resume .unit (counterStore (setSlot counterRt ("rt.depth", []) (.int 1024))), reply 0 [.fault 8]]
    expect := "engine.call.Node.get_tree(obj1); load rt.task_plan[#0]=Empty; task.wait_signal.SceneTree.process_frame(obj2); load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty; await ticket5; rt.fail.CallDepth(site) => fault(fault8) gives []" },
  -- After the script came back to object 1, the reference formed under binding 1 reads,
  -- writes and calls nothing of the new instance; one under binding 2 does (§4.2.2 point 2).
  { file := "body-counter.e", entry := "script.Counter.step", args := [.ctx .sync 0, ref 1 1, .int 4]
    store := reattached, script := [reply 0 [.fault 3]]
    expect := "rt.fail.BindingTerminated(site) => fault(fault3) gives []" },
  { file := "body-counter.e", entry := "script.Counter.step", args := [.ctx .sync 0, ref 1 2, .int 4]
    store := reattached
    expect := "load member.script.Counter.count[obj1@2]=Full(5); swap member.script.Counter.count[obj1@2]:4<-Full(5); load member.script.Counter.count[obj1@2]=Full(4) => ok(4) gives []" },
  { file := "body-counter.e", entry := "script.Counter.class.attach", args := [.ctx .sync 0, ref 1 1]
    store := reattached, script := [reply 0 [.fault 3]]
    expect := "rt.fail.BindingTerminated(site) => fault(fault3) gives []" },
  { file := "body-counter.e", entry := "script.Counter.class.attach", args := [.ctx .sync 0, ref 1 2]
    store := reattached
    expect := "swap member.script.Counter.count[obj1@2]:0<-Full(5) => ok() gives []" },
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 1]
    store := reattached
    script := [replyC 0 [obj 2] reattached, replyC 0 [.ticket 5] reattached, .resume .unit (counterStore reattached), replyC 0 [] reattached, reply 0 [.fault 6]]
    expect := "engine.call.Node.get_tree(obj1); load rt.task_plan[#0]=Empty; task.wait_signal.SceneTree.process_frame(obj2); load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty; await ticket5; load rt.task_plan[#0]=Empty; value.drop[Object](obj2); load rt.binding_live.script.Counter[obj1@1]=Full(false); rt.fail.BindingTerminated(site) => fault(fault6) gives []" },
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 2]
    store := reattached
    script := [replyC 0 [obj 2] reattached, replyC 0 [.ticket 5] reattached, .resume .unit (counterStore reattached), replyC 0 [] reattached]
    expect := "engine.call.Node.get_tree(obj1); load rt.task_plan[#0]=Empty; task.wait_signal.SceneTree.process_frame(obj2); load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty; await ticket5; load rt.task_plan[#0]=Empty; value.drop[Object](obj2); load rt.binding_live.script.Counter[obj1@2]=Full(true); load member.script.Counter.count[obj1@2]=Full(5); swap member.script.Counter.count[obj1@2]:7<-Full(5); load member.script.Counter.count[obj1@2]=Full(7); load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty; load rt.task_plan[#0]=Empty => ok() gives []" },
  -- A view to a script class keeps the binding; one to an engine class keeps the object alone.
  { file := "view-binding.e", entry := "views", args := [ref 1 2]
    expect := " => ok(obj1@2, obj1) gives []" },
  { file := "view-parts.e", entry := "views", args := [.arm "Finished" (.product [.arm "Some" (.product [ref 1 2])])]
    expect := " => ok(Finished(Some(obj1)), Finished(Some(obj1@2))) gives []" },
  { file := "view-parts.e", entry := "mixed", args := [.arm "Ok" (.product [obj 3])]
    expect := " => ok(Ok(obj3)) gives []" },
  { file := "view-parts.e", entry := "mixed", args := [.arm "Err" (.product [plain])]
    expect := " => ok(Err(ref1)) gives [ref1]" },
  { file := "view-parts.e", entry := "lent", args := [.arm "Ok" (.product [.handle 2])]
    script := [rel], expect := "inspect(Ok(#2)) => ok() gives []" },
  { file := "view-parts.e", entry := "lent", args := [.arm "Err" (.product [plain])]
    script := [rel], expect := "inspect(Err(ref1)) => ok() gives []" },
  -- The stop self-check (§8.2.3 point 5): a planned stop ends a task at its next check, and a
  -- helper called in it; sync(i) does not look.
  { file := "body-counter.e", entry := "script.Counter.tick", args := [.ctx .run 0, ref 1 1]
    store := counterRt, script := [replyC 0 [obj 2] (counterRt ++ [(("rt.task_plan", [.handle 0]), .reason 9)])]
    expect := "engine.call.Node.get_tree(obj1); load rt.task_plan[#0]=Full(reason9) => stop(reason9) gives []" },
  { file := "body-counter.e", entry := "script.Counter.step", args := [.ctx .run 0, ref 1 1, .int 4]
    store := counterRt ++ [((countSlot, [ref 1 1]), .int 5), (("rt.task_plan", [.handle 0]), .reason 9)]
    expect := "load member.script.Counter.count[obj1@1]=Full(5); swap member.script.Counter.count[obj1@1]:4<-Full(5); load member.script.Counter.count[obj1@1]=Full(4); load rt.task_plan[#0]=Full(reason9) => stop(reason9) gives []" },
  -- A stop after task.start releases the Task[()] it got through task.release(Task).
  { file := "body-counter.e", entry := "script.Counter._ready", args := [.ctx .run 0, ref 1 1]
    store := counterRt, script := [replyC 0 [.handle 7] (counterRt ++ [(("rt.task_plan", [.handle 0]), .reason 9)]), replyC 0 []]
    expect := "task.start.script.Counter.tick(run(#0), obj1@1); load rt.task_plan[#0]=Full(reason9); task.release(#7) => stop(reason9) gives []" },
  { file := "body-counter.e", entry := "script.Counter.step", args := [.ctx .sync 0, ref 1 1, .int 4]
    store := counterRt ++ [((countSlot, [ref 1 1]), .int 5), (("rt.task_plan", [.handle 0]), .reason 9)]
    expect := "load member.script.Counter.count[obj1@1]=Full(5); swap member.script.Counter.count[obj1@1]:4<-Full(5); load member.script.Counter.count[obj1@1]=Full(4) => ok(4) gives []" },
  { file := "body-counter.e", entry := "script.Counter.extends._ready", args := [.ctx .sync 0, ref 1 1]
    store := counterRt, script := [replyC 0 [.handle 7], replyC 0 [], replyC 0 []]
    expect := "task.start.script.Counter.tick(sync(0), obj1@1); task.detach(#7, obj1@1); task.release(#7) => ok() gives []" },
  { file := "body-counter.e", entry := "script.Counter.extends._ready", args := [.ctx .sync 0, ref 1 1]
    store := counterRt, script := [replyC 0 [.handle 7], replyC 1 [.fault 2], replyC 0 []]
    expect := "task.start.script.Counter.tick(sync(0), obj1@1); task.detach(#7, obj1@1); task.release(#7) => fault(fault2) gives []" },
  { file := "body-counter.e", entry := "script.Counter.extends._ready", args := [.ctx .sync 0, ref 1 1]
    store := setSlot counterRt ("rt.depth", []) (.int 1024), script := [reply 0 [.fault 8]]
    expect := "rt.fail.CallDepth(site) => fault(fault8) gives []" },
  { file := "scopes.e", entry := "nest", args := [item 1, .int 5, .fault 9]
    script := [reply 0 [item 10], reply 0 [item 11], reply 0 [.int 7], rel, reply 0 [.int 3], rel, rel]
    expect := "make(5); make(6); use(ref11); release(ref11); use(ref10); release(ref10); release(ref1) => ok(3) gives []" },
  { file := "scopes.e", entry := "nest", args := [item 1, .int (-1), .fault 9]
    script := [reply 0 [item 10], reply 0 [item 11], rel, rel, rel]
    expect := "make(-1); make(0); release(ref11); release(ref10); release(ref1) => ok(-1) gives []" },
  { file := "scopes.e", entry := "nest", args := [item 1, .int 5, .fault 9]
    script := [reply 0 [item 10], reply 0 [item 11], reply 0 [.int 0], rel, rel, rel]
    expect := "make(5); make(6); use(ref11); release(ref11); release(ref10); release(ref1) => fault(fault9) gives []" },
  { file := "scopes.e", entry := "nest", args := [item 1, .int 5, .fault 9]
    script := [reply 1 [.fault 4], rel]
    expect := "make(5); release(ref1) => fault(fault4) gives []" },
  { file := "scopes.e", entry := "nest", args := [item 1, .int 5, .fault 9]
    script := [reply 0 [item 10], reply 0 [item 11], reply 1 [.fault 4], rel, rel, rel]
    expect := "make(5); make(6); use(ref11); release(ref11); release(ref10); release(ref1) => fault(fault4) gives []" },
  { file := "loop.e", entry := "count", args := [item 1, .int 2]
    script := [reply 0 [item 20], reply 0 [.int 5], rel, reply 0 [item 21], reply 0 [.int 0], rel, rel]
    expect := "make(0); use(ref20); release(ref20); make(1); use(ref21); release(ref21); release(ref1) => ok(5) gives []" },
  { file := "loop.e", entry := "count", args := [item 1, .int 0], script := [rel]
    expect := "release(ref1) => ok(0) gives []" },
  { file := "await.e", entry := "task", args := [item 1, .int 3]
    script := [reply 0 [item 30], reply 0 [.ticket 7], reply 0 [item 31], .stop (.reason 2) {}, rel, rel, rel]
    expect := "make(3); wait(ref30); make(3); await ticket7 => stop(reason2) gives [] hands [ref1, ref30, ref31]" },
  { file := "await.e", entry := "task", args := [item 1, .int 3]
    script := [reply 0 [item 30], reply 0 [.ticket 7], reply 0 [item 31], .resume (.int 4) {}, reply 0 [.int 6], rel, rel, rel]
    expect := "make(3); wait(ref30); make(3); await ticket7; use(ref31); release(ref31); release(ref30) => ok(10) gives [] hands [ref1]" },
  { file := "swap.e", entry := "replace", args := [item 1, item 2], store := [(("child", [item 1]), item 9)]
    script := [reply 0 [], rel]
    expect := "swap child[ref1]:ref2<-Full(ref9); consume(ref9); release(ref1) => ok(true) gives []" },
  { file := "swap.e", entry := "replace", args := [item 1, item 2], script := [rel]
    expect := "swap child[ref1]:ref2<-Empty; release(ref1) => ok(false) gives []" },
  { file := "swap.e", entry := "clear", args := [item 1], store := [(("child", [item 1]), item 5)], script := [rel]
    expect := "swap child[ref1]:Empty<-Full(ref5); release(ref5) => ok(true) gives []" },
  { file := "swap.e", entry := "clear", args := [item 1]
    expect := "swap child[ref1]:Empty<-Empty => ok(true) gives []" },
  { file := "keep.e", entry := "keep", args := [.int 3]
    script := [reply 0 [item 80], reply 0 [item 81], rel, reply 0 []]
    expect := "make(3); make(3); release(ref80); consume(ref81) => ok(3) gives []" },
  { file := "give.e", entry := "f", args := [.int 3]
    script := [reply 0 [item 70, item 71], rel, rel]
    expect := "two(3); release(ref71); release(ref70) => ok(3) gives []" },
  { file := "order.e", entry := "order", args := [.int 3]
    script := [reply 0 [.int 4, .int 5], reply 0 [.int 1], .reply 0 [.int 2] (({} : Store).insert (0, [.int 3]) (.int 10))]
    expect := "pair(3); tick(4); tick(5); load cell[3]=Full(10); swap cell[3]:5<-Full(10) => ok(5, false) gives []" },
  { file := "order.e", entry := "order", args := [.int 3]
    script := [reply 0 [.int 4, .int 5], reply 0 [.int 1], reply 0 [.int 2], reply 0 [.fault 7]]
    expect := "pair(3); tick(4); tick(5); load cell[3]=Empty; rt.fail.CellEmpty(site) => fault(fault7) gives []" },
  { file := "merge.e", entry := "pick", args := [.bool false, .int 2]
    script := [reply 0 [item 40], reply 0 [.int 7], rel]
    expect := "make(2); use(ref40); release(ref40) => ok(7) gives []" },
  { file := "merge.e", entry := "pick", args := [.bool true, .int 2]
    script := [reply 0 [item 41], reply 0 [.int 8], rel]
    expect := "make(3); use(ref41); release(ref41) => ok(8) gives []" },
  { file := "merge.e", entry := "pick", args := [.bool true, .int 2]
    script := [reply 1 [.fault 3]]
    expect := "make(3) => fault(fault3) gives []" },
  { file := "walk.e", entry := "walk", args := [item 1, .int 1]
    script := [reply 0 [item 50], reply 0 [item 60], rel, reply 0 [item 61], rel, rel, rel]
    expect := "make(1); make(0); release(ref60); make(1); release(ref61); release(ref50); release(ref1) => ok(1) gives []" },
  { file := "walk.e", entry := "walk", args := [item 1, .int 1]
    script := [reply 0 [item 50], reply 0 [item 60], rel, reply 1 [.fault 5], rel, rel]
    expect := "make(1); make(0); release(ref60); make(1); release(ref50); release(ref1) => fault(fault5) gives []" },
  -- Σ⑤ marks which reply is an error; a normal reply may carry a Fault as data.
  { file := "data.e", entry := "look", args := [.int 5], script := [reply 0 [.fault 3]]
    expect := "probe(5) => ok(fault3) gives []" },
  { file := "data.e", entry := "look", args := [.int 5], script := [reply 1 [.fault 3]]
    expect := "probe(5) => fault(fault3) gives []" },
  -- A final entry releases nothing at its exits and hands the rest to the
  -- finisher in establishment order: o, a, c (a and b are one object).
  { file := "final.e", entry := "body", args := [item 1, .int 3]
    script := [reply 0 [item 9], reply 0 [item 5], reply 0 [item 9], reply 0 [.ticket 7], .resume (.int 4) {}]
    expect := "make(3); make(3); make(3); wait(ref9); await ticket7 => ok(ref9) gives [ref9] hands [ref1, ref9, ref5]" },
  { file := "final.e", entry := "body", args := [item 1, .int 3]
    script := [reply 0 [item 9], reply 0 [item 5], reply 0 [item 9], reply 0 [.ticket 7], .stop (.reason 2) {}]
    expect := "make(3); make(3); make(3); wait(ref9); await ticket7 => stop(reason2) gives [] hands [ref1, ref9, ref5, ref9]" },
  { file := "final.e", entry := "body", args := [item 1, .int 3]
    script := [reply 0 [item 9], reply 1 [.fault 4]]
    expect := "make(3); make(3) => fault(fault4) gives [] hands [ref1, ref9]" },
  -- §4.1.3 point 2: woken at depth 1024, the task does not resume; it raises CallDepth at
  -- the await, before note, and hands what it holds to its finisher.
  { file := "deep-wake.e", entry := "body", args := [item 1, .int 3]
    script := [reply 0 [item 9], reply 0 [.ticket 7], .resume (.int 4) (depthStore 1024), reply 0 [.fault 8]]
    expect := "make(3); wait(ref9); await ticket7; rt.fail.CallDepth(site) => fault(fault8) gives [] hands [ref1, ref9]" },
  -- One layer less resumes, and the call after note enters layer 1024.
  { file := "deep-wake.e", entry := "body", args := [item 1, .int 3]
    script := [reply 0 [item 9], reply 0 [.ticket 7], .resume (.int 4) (depthStore 1023), .reply 0 [] (depthStore 1023)]
    expect := "make(3); wait(ref9); await ticket7; note(4) => ok(ref9) gives [ref9] hands [ref1]" },
  -- §4.3.1 point 2: var a = v1; var b = v2; a = v3 releases v1 at once, then b, then a.
  { file := "reassign.e", entry := "three", args := [.int 7]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [item 3], rel, rel, rel]
    expect := "make(1); make(2); make(3); release(ref1); release(ref2); release(ref3) => ok(7) gives []" },
  -- var a; var b = v2; a = v3; use(a): the placeholder releases nothing, a is read without
  -- a case, and it still goes after b.
  { file := "reassign.e", entry := "later", args := [.int 7]
    script := [reply 0 [item 2], reply 0 [item 3], reply 0 [.int 4], rel, rel]
    expect := "make(2); make(3); use(ref3); release(ref2); release(ref3) => ok(4) gives []" },
  -- var x; var b = make(100); while i < k: x = make(i); use(x). Each old value goes at
  -- once, and at the end b, then x.
  { file := "first-value.e", entry := "looped", args := [.int 2]
    script := [reply 0 [item 9], reply 0 [item 5], reply 0 [.int 0], reply 0 [item 6], rel, reply 0 [.int 0], rel, rel]
    expect := "make(100); make(0); use(ref5); make(1); release(ref5); use(ref6); release(ref9); release(ref6) => ok(2) gives []" },
  { file := "first-value.e", entry := "looped", args := [.int 0]
    script := [reply 0 [item 9], rel]
    expect := "make(100); release(ref9) => ok(0) gives []" },
  -- var x; var c = make(1); if b: x = make(2). x keeps its position before c.
  { file := "first-value.e", entry := "branched", args := [.bool true]
    script := [reply 0 [item 1], reply 0 [item 5], reply 0 [.int 3], rel, rel]
    expect := "make(1); make(2); use(ref5); release(ref1); release(ref5) => ok(3) gives []" },
  { file := "first-value.e", entry := "branched", args := [.bool false]
    script := [reply 0 [item 1], rel]
    expect := "make(1); release(ref1) => ok(0) gives []" },
  -- A final exit hands a (v3) before b.
  { file := "reassign.e", entry := "body", args := [.int 7]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [item 3], rel]
    expect := "make(1); make(2); make(3); release(ref1) => ok(7) gives [] hands [ref3, ref2]" },
  -- §8.2.1: the type carries a holding, but the object is not RefCounted. It is
  -- released all the same, and there is nothing to hand over.
  { file := "reassign.e", entry := "body", args := [.int 7]
    script := [reply 0 [obj 1], reply 0 [obj 2], reply 0 [item 3], rel]
    expect := "make(1); make(2); make(3); release(obj1) => ok(7) gives [] hands [ref3]" },
  -- §4.3.1 point 3: self is an Unowned, so a method ends without releasing it.
  { file := "body-s09-no-extends.e", entry := "script.Plain.bump", args := [.ctx .sync 0, plain, .int 2]
    store := [((plainSlot, [plain]), .int 5), (("rt.binding_live.script.Plain", [plain]), .bool true)]
    expect := "load member.script.Plain.count[ref1@1]=Full(5); swap member.script.Plain.count[ref1@1]:7<-Full(5); load member.script.Plain.count[ref1@1]=Full(7) => ok(7) gives []" },
  -- §8.2.1: a receiver is viewed before the arguments run, and x is released once, at
  -- the end of its scope.
  { file := "unowned.e", entry := "attack", args := [.int 7]
    script := [reply 0 [plain], rel]
    expect := "make(7); release(ref1@1) => ok(4) gives []" },
  { file := "unowned.e", entry := "captured", args := [plain], expect := " => ok(2) gives []" },
  -- `self` of a derived class calls a method of the base class.
  { file := "unowned.e", entry := "special", args := [plain], expect := " => ok(3) gives []" },
  { file := "unowned.e", entry := "direct", args := [plain], script := [rel]
    expect := "release(ref1@1) => ok(5) gives []" },
  { file := "unowned.e", entry := "scoped", args := [.int 7]
    script := [reply 0 [plain], reply 0 [.int 3], rel]
    expect := "make(7); use(ref1@1, ref1@1); release(ref1@1) => ok(3) gives []" },
  -- §8.2.1: a product takes over the holdings of its parts and gives them all away at once.
  { file := "parts.e", entry := "build", args := [.int 5]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [.int 9]]
    expect := "make(1); make(2); look((ref2, 5, ref1)) => ok((ref2, 5, ref1)) gives [ref2, ref1]" },
  { file := "parts.e", entry := "read", args := [pose], script := [reply 0 [.int 4], rel]
    expect := "use(ref1); drop_pose((ref2, 5, ref1)) => ok(9) gives []" },
  -- A `case` with the arm `fields` takes it apart: the parts are held in their order and
  -- released in reverse (§4.3.1 point 4).
  { file := "parts.e", entry := "apart", args := [pose], script := [reply 0 [.int 4], rel, rel]
    expect := "use(ref2); release(ref1); release(ref2) => ok(9) gives []" },
  { file := "parts.e", entry := "carry", args := [.arm "Both" (.product [item 1, item 2])]
    script := [reply 0 [.int 4], rel, rel]
    expect := "use(ref2); release(ref2); release(ref1) => ok(4) gives []" },
  { file := "parts.e", entry := "carry", args := [.arm "Idle" .unit], expect := " => ok(0) gives []" },
  -- On a borrow it lends the parts, also past a step that yields, and the whole stays held.
  { file := "parts.e", entry := "peek", args := [.arm "Give" (.product [item 1, .int 3])]
    script := [reply 0 [.int 4], reply 0 [.int 6], rel]
    expect := "use(ref1); use(ref1); drop_order(Give(ref1, 3)) => ok(10) gives []" },
  { file := "parts.e", entry := "flip", args := [.arm "LEFT" .unit], expect := " => ok(RIGHT) gives []" },
  { file := "parts.e", entry := "boxed", args := [.arm "RIGHT" .unit], script := [rel]
    expect := "drop_box(Lost(RIGHT)) => ok(2) gives []" },
  { file := "parts.e", entry := "maybe", args := [.bool true]
    script := [reply 0 [item 3], reply 0 [.int 7], rel]
    expect := "make(3); use(ref3); drop_maybe(Some(ref3)) => ok(7) gives []" },
  { file := "parts.e", entry := "maybe", args := [.bool false], script := [rel]
    expect := "drop_maybe(None) => ok(0) gives []" },
  -- §8.2.2: a slot keeps values with parts. What carries a holding is lent until the next
  -- request or `swap`; a `swap` takes the new value's holdings and gives the old value's.
  { file := "slots.e", entry := "shift", args := [item 9, .int 3], store := [(("pos", [item 9]), .product [.int 4, .int 5])]
    expect := "load pos[ref9]=Full((4, 5)); swap pos[ref9]:(7, 5)<-Full((4, 5)) => ok(5) gives []" },
  { file := "slots.e", entry := "name", args := [item 9], store := [(("who", [item 9]), named 1)], script := [reply 0 [item 1]]
    expect := "load who[ref9]=Full((ref1, (4, 5))); copy(ref1) => ok(ref1) gives [ref1]" },
  { file := "slots.e", entry := "name", args := [item 9], script := [reply 0 [.fault 4]], expect := "load who[ref9]=Empty; rt.fail.SlotEmpty(site) => fault(fault4) gives []" },
  { file := "slots.e", entry := "size", args := [item 9], store := [(("who", [item 9]), named 1)], script := [reply 0 [.int 7]]
    expect := "load who[ref9]=Full((ref1, (4, 5))); use(ref1) => ok(12) gives []" },
  { file := "slots.e", entry := "latest", args := [item 9]
    store := [(("last", [item 9]), .arm "Some" (.product [item 2])), (("who", [item 9]), named 1)], script := [reply 0 [.int 7]]
    expect := "load last[ref9]=Full(Some(ref2)); load who[ref9]=Full((ref1, (4, 5))); look(ref2, ref1) => ok(7) gives []" },
  { file := "slots.e", entry := "latest", args := [item 9], store := [(("last", [item 9]), .arm "None" .unit)], expect := "load last[ref9]=Full(None) => ok(0) gives []" },
  { file := "slots.e", entry := "rename", args := [item 9, item 3], store := [(("who", [item 9]), named 1)], script := [rel]
    expect := "swap who[ref9]:(ref3, (0, 0))<-Full((ref1, (4, 5))); drop_named((ref1, (4, 5))) => ok() gives []" },
  { file := "slots.e", entry := "keep", args := [item 9], store := [(("who", [item 9]), named 1)]
    script := [reply 0 [item 1], reply 0 [.int 7], reply 0 [.int 8], rel], expect := "load who[ref9]=Full((ref1, (4, 5))); copy(ref1); use(ref1); use(ref1); release(ref1) => ok(15) gives []" },
  { file := "slots.e", entry := "marked", args := [item 9, .unit], store := [(("mark", [item 9]), .unit)], expect := "swap mark[ref9]:()<-Full(()); load mark[ref9]=Full(()) => ok(()) gives []" },
  -- The loan from `who` lasts over a `case` with no way that ends it, one of which returns.
  { file := "slots.e", entry := "either", args := [item 9, .bool true], store := [(("who", [item 9]), named 1)]
    script := [reply 0 [.int 7]], expect := "load who[ref9]=Full((ref1, (4, 5))); use(ref1) => ok(10) gives []" },
  -- It ends on one way here, and nothing after uses it.
  { file := "slots.e", entry := "settle", args := [item 9, .bool true], store := [(("who", [item 9]), named 1)]
    script := [keeps [.int 7]]
    expect := "load who[ref9]=Full((ref1, (4, 5))); use(ref1); load who[ref9]=Full((ref1, (4, 5))) => ok(11) gives []" },
  -- Each round of a loop reads the slot anew.
  { file := "slots.e", entry := "total", args := [item 9, .int 2], store := [(("who", [item 9]), named 1)]
    script := [keeps [.int 7], keeps [.int 8], keeps [.int 1]]
    expect := "load who[ref9]=Full((ref1, (4, 5))); use(ref1); load who[ref9]=Full((ref1, (4, 5))); use(ref1); load who[ref9]=Full((ref1, (4, 5))); use(ref1) => ok(16) gives []" },
  -- Two families and two requests of one name, for other types.
  { file := "rows.e", entry := "get", args := [item 9]
    store := [(("ready[Item]", [item 9]), .bool true), (("cell[Item]", [item 9]), .arm "Some" (.product [item 1]))]
    script := [reply 0 [.arm "Some" (.product [item 1])]], expect := "load cell[Item][ref9]=Full(Some(ref1)); value.copy[Item?](Some(ref1)) => ok(Some(ref1)) gives [ref1]" },
  { file := "rows.e", entry := "get", args := [item 9], script := [reply 0 [.fault 4]], expect := "rt.fail.NotReady(site) => fault(fault4) gives []" },
  { file := "rows.e", entry := "put", args := [item 9, .arm "Some" (.product [item 2])]
    store := [(("ready[Item]", [item 9]), .bool true), (("ready[int]", [item 9]), .bool true)], script := [reply 0 []], expect := "swap cell[Item][ref9]:Some(ref2)<-Empty => ok() gives []" },
  -- What only a write needs is checked behind what a read needs too.
  { file := "rows.e", entry := "put", args := [item 9, .arm "Some" (.product [item 2])]
    store := [(("ready[Item]", [item 9]), .bool true)], script := [reply 0 [.fault 4], reply 0 []], expect := "rt.fail.ReadOnly(site); value.drop[Item?](Some(ref2)) => fault(fault4) gives []" },
  { file := "rows.e", entry := "count", args := [item 9]
    store := [(("ready[Item]", [item 9]), .bool true), (("cell[Item]", [item 9]), .arm "Some" (.product [item 1]))]
    script := [.reply 0 [item 1] (({} : Store).insert (3, [item 1]) (.int 4)), reply 0 []], expect := "load cell[Item][ref9]=Full(Some(ref1)); value.copy[Item](ref1); load cell[int][ref1]=Full(4); release(ref1) => ok(5) gives []" },
  -- Primitives that the program lists: with a precondition, on texts that are lent, by the
  -- number of an enum, and one of the host, of which only that it gives the same again is known.
  { file := "listed.e", entry := "wrap", args := [.int 7, .int 4], expect := " => ok(3) gives []" },
  { file := "listed.e", entry := "wrap", args := [.int 7, .int 0], script := [reply 0 [.fault 4]], expect := "rt.fail.IntDivByZero(site) => fault(fault4) gives []" },
  { file := "listed.e", entry := "named", args := [item 9, .text .string "axe"]
    store := [(("title", [item 9]), .text .string "axe")], script := [reply 0 []], expect := "load title[ref9]=Full(\"axe\"); value.drop[String](\"axe\") => ok(3) gives []" },
  { file := "listed.e", entry := "named", args := [item 9, .text .string "axe"]
    store := [(("title", [item 9]), .text .string "sword")], script := [reply 0 []], expect := "load title[ref9]=Full(\"sword\"); load title[ref9]=Full(\"sword\"); value.drop[String](\"axe\") => ok(5) gives []" },
  { file := "enum-closed.e", entry := "script.A.func.flip", args := [.ctx .sync 0, .arm "LEFT" .unit], expect := " => ok(RIGHT) gives []" },
  { file := "enum-closed.e", entry := "script.A.func.code", args := [.ctx .sync 0, .int 5]
    script := [reply 0 [.arm "RIGHT" .unit]], expect := "enum.of[script.A.Side](5) => ok(6) gives []" },
  { file := "listed.e", entry := "side", args := [.arm "RIGHT" .unit], expect := " => ok(5) gives []" },
  { file := "listed.e", entry := "clamped", args := [.int 50], expect := " => ok(0) gives []" },
  -- The description of a type, as an operand.
  { file := "types.e", entry := "make", args := [], script := [reply 0 [item 1]], expect := "object.new[Item](type Item) => ok(ref1) gives [ref1]" },
  -- Two names of one container's type: the value goes on as it is, or lent.
  { file := "boxes.e", entry := "lent", args := [.handle 1], script := [reply 0 [.int 3]], expect := "sum(#1) => ok(3) gives []" },
  { file := "boxes.e", entry := "held", args := [.handle 1], script := [reply 0 [.int 3], reply 0 []], expect := "sum(#1); drop[Array](#1) => ok(3) gives []" },
  { file := "boxes.e", entry := "turned", args := [.handle 1], script := [reply 0 [.handle 2], reply 0 []], expect := "copy[Array](#1); drop[Array](#1) => ok(#2) gives [#2]" },
  { file := "boxes.e", entry := "itself", args := [.int 4, .handle 1], script := [reply 0 [.int 3], reply 0 []], expect := "sum(#1); drop[Array](#1) => ok(7) gives []" },
  { file := "boxes.e", entry := "up", args := [obj 3, item 1], script := [reply 0 [.int 3], reply 0 []], expect := "below(obj3, ref1); drop[Resource](ref1) => ok(3) gives []" },
  { file := "boxes.e", entry := "maybe", args := [.arm "Some" (.product [item 1])], expect := " => ok(Some(ref1)) gives [ref1]" },
  { file := "types.e", entry := "size", args := [], script := [reply 0 [.int 3]], expect := "text.of[Array[Item]](type Array[Item]) => ok(3) gives []" },
  -- A `match` with guards and patterns, over an enum with payloads.
  { file := "match.e", entry := "script.A.func.worth", args := [.ctx .sync 0, .arm "Idle" .unit], script := [reply 0 []], expect := "value.drop[script.A.Order](Idle) => ok(0) gives []" },
  -- Reassigned in a loop: each old value goes at once; at the end b, then a.
  { file := "reloop.e", entry := "spin", args := [.int 2]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [item 11], rel, reply 0 [item 12], rel, rel, rel]
    expect := "make(1); make(2); make(10); release(ref1); make(11); release(ref11); release(ref2); release(ref12) => ok(2) gives []" },
  -- var t, first assigned in a loop: the placeholder goes without a request, then each old value at once.
  { file := "unset.e", entry := "inloop", args := [.int 3]
    script := [reply 0 [.full (item 5)], reply 0 [.full (item 6)], rel, rel]
    expect := "find(1); find(2); release(ref5); release(ref6) => ok(3) gives []" },
  { file := "unset.e", entry := "inloop", args := [.int 3]
    script := [reply 0 [.empty], reply 0 [.full (item 6)], rel]
    expect := "find(1); find(2); release(ref6) => ok(3) gives []" },
  { file := "unset.e", entry := "inloop", args := [.int 1]
    expect := " => ok(1) gives []" },
  -- var t; var c = make(1); if b: t = find(2). t keeps its position before c.
  { file := "unset.e", entry := "inbranch", args := [.bool true]
    script := [reply 0 [item 1], reply 0 [.full (item 5)], rel, rel]
    expect := "make(1); find(2); release(ref1); release(ref5) => ok(7) gives []" },
  { file := "unset.e", entry := "inbranch", args := [.bool false]
    script := [reply 0 [item 1], rel]
    expect := "make(1); release(ref1) => ok(7) gives []" },
  -- var a = find(1); var c = make(2); if b: a = None. The old a goes at once.
  { file := "unset.e", entry := "clear", args := [.bool true]
    script := [reply 0 [.full (item 5)], reply 0 [item 2], rel, rel]
    expect := "find(1); make(2); release(ref5); release(ref2) => ok(7) gives []" },
  { file := "unset.e", entry := "clear", args := [.bool false]
    script := [reply 0 [.full (item 5)], reply 0 [item 2], rel, rel]
    expect := "find(1); make(2); release(ref2); release(ref5) => ok(7) gives []" },
  -- `take [1, 0]`: the entry's holdings are still established in parameter order, a then b,
  -- so the exit releases b, then a (§4.3.1).
  { file := "take.e", entry := "g", args := [item 1, item 2], script := [rel, rel]
    expect := "release(ref2); release(ref1) => ok(1) gives []" },
  -- A value with a holding moves to a new place: a join parameter typed Node (jump-take),
  -- one taking over a position (param-at), replace's position (replace-move, from the
  -- case payload in case-replace and replace-case). Each is released once, by its new name.
  { file := "jump-take.e", entry := "f", args := [.int 3], script := [reply 0 [item 5], rel]
    expect := "make(3); release(ref5) => ok(3) gives []" },
  { file := "param-at.e", entry := "f", args := [.int 3], script := [reply 0 [item 5], reply 0 [.int 1], rel]
    expect := "make(1); use(ref5); release(ref5) => ok(3) gives []" },
  { file := "replace-move.e", entry := "steal", args := [.int 3], script := [reply 0 [item 1], reply 0 [item 2], rel, rel]
    expect := "make(1); make(2); release(ref1); release(ref2) => ok(3) gives []" },
  { file := "case-replace.e", entry := "f", args := [.int 3], script := [reply 0 [item 1], reply 0 [.full (item 5)], rel, rel]
    expect := "make(1); find(2); release(ref1); release(ref5) => ok(3) gives []" },
  { file := "replace-case.e", entry := "f", args := [.int 3], script := [reply 0 [.full (item 5)], rel]
    expect := "find(2); release(ref5) => ok(3) gives []" },
  -- Integer division: where the divisor is 0 the op is the error IntDivByZero at its site,
  -- raised by the request Σ marks for it; leaving by that error releases n.
  { file := "div.e", entry := "quot", args := [.int 7, .int 2]
    script := [reply 0 [item 5], rel]
    expect := "make(1); release(ref5) => ok(3) gives []" },
  { file := "div.e", entry := "quot", args := [.int 7, .int 0]
    script := [reply 0 [item 5], reply 0 [.fault 4], rel]
    expect := "make(1); failDiv(site); release(ref5) => fault(fault4) gives []" },
  -- A literal divisor that is not 0 needs no check; a literal 0 is still checked.
  { file := "div.e", entry := "quot7", args := [.int 15]
    expect := " => ok(2) gives []" },
  { file := "div.e", entry := "quot0", args := [.int 15], script := [reply 0 [.fault 4]]
    expect := "failDiv(site) => fault(fault4) gives []" },
  -- var t: Node, first assigned in a loop: use borrows the new value n, then Full takes
  -- over its holding.
  { file := "unset.e", entry := "wrap", args := [.int 2]
    script := [reply 0 [item 5], reply 0 [.int 1], reply 0 [item 6], reply 0 [.int 1], rel, rel]
    expect := "make(0); use(ref5); make(1); use(ref6); release(ref5); release(ref6) => ok(2) gives []" },
  -- Out of a loop by falling through its join: the code after it uses the new value, which
  -- keeps the position of a, before b.
  { file := "after.e", entry := "after", args := [.int 1]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [item 11], rel, reply 0 [.int 5], rel, rel]
    expect := "make(1); make(2); make(10); release(ref1); use(ref11); release(ref2); release(ref11) => ok(5) gives []" },
  { file := "after.e", entry := "after", args := [.int 0]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [.int 5], rel, rel]
    expect := "make(1); make(2); use(ref1); release(ref2); release(ref1) => ok(5) gives []" },
  -- The same without naming the new value after the join: it is still released in a's position.
  { file := "after.e", entry := "drop", args := [.int 1]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [item 11], rel, rel, rel]
    expect := "make(1); make(2); make(10); release(ref1); release(ref2); release(ref11) => ok(1) gives []" },
  -- A parameter marked only held comes after the holdings the join was entered with.
  { file := "append.e", entry := "acc", args := [.int 1]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [item 10], rel, reply 0 [.int 5], rel, rel]
    expect := "make(1); make(2); make(10); release(ref2); use(ref10); release(ref10); release(ref1) => ok(1) gives []" },
  -- Two definitions of one join jump to each other, both holding a at a0's position.
  { file := "siblings.e", entry := "ping", args := [.int 3]
    script := [reply 0 [item 1], reply 0 [item 2], reply 0 [item 11], rel, reply 0 [item 13], rel, rel, rel]
    expect := "make(1); make(2); make(11); release(ref1); make(13); release(ref11); release(ref2); release(ref13) => ok(4) gives []" },
  -- A host that answers with values of other types than Σ declares: both stop for the same reason.
  { file := "wrongtype.e", entry := "drop", args := [.int 3], script := [reply 0 [.int 5], rel]
    expect := "make(3); release(5) => ok(3) gives []" },
  { file := "wrongtype.e", entry := "look", args := [.int 3], script := [reply 0 [.int 5]]
    expect := "find(3) => stuck CoreK.Stuck.badValue" },
  { file := "wrongtype.e", entry := "look", args := [.int 3], script := [reply 0 [.bool true]]
    expect := "find(3) => stuck CoreK.Stuck.noArm" },
  { file := "wrongtype.e", entry := "clear", args := [.int 3], script := [reply 0 [.int 5]]
    expect := "find(3) => stuck CoreK.Stuck.badValue" },
  { file := "wrongtype.e", entry := "clear", args := [.int 3], script := [reply 0 [.bool false]]
    expect := "find(3) => stuck CoreK.Stuck.noArm" },
  { file := "wrongtype.e", entry := "clear", args := [.int 3], script := [reply 0 [.full (.int 5)], rel]
    expect := "find(3); release(5) => ok(3) gives []" },
  { file := "wrongtype.e", entry := "add", args := [.int 3], script := [reply 0 [item 5]]
    expect := "count(3) => stuck CoreK.Stuck.badOp" },
  { file := "wrongtype.e", entry := "pick", args := [.int 3], script := [reply 0 [.int 3]]
    expect := "flag(3) => stuck CoreK.Stuck.badValue" },
  { file := "wrongtype.e", entry := "pick", args := [.int 3], script := [reply 0 [.empty]]
    expect := "flag(3) => stuck CoreK.Stuck.noArm" },
  { file := "wrongtype.e", entry := "body", args := [.int 3], script := [reply 0 [.int 5], reply 0 [.int 6]]
    expect := "make(3); make(3) => ok(5) gives []" },
  { file := "wrongtype.e", entry := "tick", args := [.int 3], script := [reply 0 [.int 7], .resume (item 4) {}]
    expect := "wait(3); await 7 => ok(ref4) gives []" },
  -- §3.3 point 1: the default is that of the method entered, 1, and then 3. An
  -- entry of the class stands between the slot and the method, which takes one more argument.
  { file := "dispatch.e", entry := "script.A.func.strike", args := [.ctx .sync 0, seen "script.A.Enemy"]
    store := enemyStore 10, script := [rel]
    expect := "load member.script.A.Enemy.hp[obj1@1:script.A.Enemy]=Full(10); swap member.script.A.Enemy.hp[obj1@1:script.A.Enemy]:9<-Full(10); load member.script.A.Enemy.hp[obj1@1:script.A.Enemy]=Full(9); load member.script.A.Enemy.hp[obj1@1:script.A.Enemy]=Full(9); swap member.script.A.Enemy.hp[obj1@1:script.A.Enemy]:6<-Full(9); load member.script.A.Enemy.hp[obj1@1:script.A.Enemy]=Full(6); value.drop[script.Shared.Damageable](obj1@1:script.A.Enemy) => ok(15) gives []" },
  { file := "dispatch.e", entry := "script.A.func.strike", args := [.ctx .sync 0, seen "script.A.Enemy"]
    store := enemyStore 10 false, script := [reply 0 [.fault 3], rel]
    expect := "rt.fail.BindingTerminated(site); value.drop[script.Shared.Damageable](obj1@1:script.A.Enemy) => fault(fault3) gives []" }
]

/-! ## Dispatch

`by-class.e` has callers that know only a class or an interface. `Base` and `Sub`, whose `hurt`
calls `Base`'s, are nodes. `Low` has no `hurt` of its own. `Kept` is `RefCounted` and has nothing
in common with them but the interface. A class that declares `hurt` again has a row for each of
the two slots. -/

/-- The store of a run on `v`: whether its binding holds, seen through each of the
two, and the call depth. -/
def classStore (v : Value) (live : Bool := true) (depth : Int64 := 0) : List Slot :=
  [(("rt.binding_live.script.Base", [v]), .bool live), (("rt.binding_live.script.Hit", [v]), .bool live), (("rt.depth", []), .int depth)]

def classCases : List RunCase :=
  let run (entry cls : String) (script : List Input) (expect : String) : RunCase :=
    { file := "by-class.e", entry, args := [.ctx .sync 0, seen cls, .int 4], store := classStore (seen cls), script, expect }
  let twice := run "script.Base.func.twice"
  let strike := run "script.A.func.strike"
  [ -- §2.6.3.2: a call of `self` enters the method of the object's class, `super` the one it names.
    twice "script.Base" [] " => ok(5) gives []", twice "script.Sub" [] " => ok(50) gives []", twice "script.Low" [] " => ok(50) gives []",
    -- The same body through the interface.
    strike "script.Base" [rel] "value.drop[script.Hit](obj1@1:script.Base) => ok(4) gives []",
    strike "script.Low" [rel] "value.drop[script.Hit](obj1@1:script.Low) => ok(40) gives []",
    strike "script.Kept" [rel, rel] "test.note(4); value.drop[script.Hit](ref1@1:script.Kept) => ok(-4) gives []",
    -- An object whose class has nothing there: no checked program makes one.
    twice "script.Other" [] " => stuck CoreK.Stuck.noEntry",
    -- §4.2.2 point 2, §4.1.3 point 2: the binding is checked before the depth, each at the call.
    { twice "script.Sub" [reply 0 [.fault 3]] "rt.fail.BindingTerminated(site) => fault(fault3) gives []" with
      store := classStore (seen "script.Sub") false 1024 },
    { twice "script.Sub" [reply 0 [.fault 8]] "rt.fail.CallDepth(site) => fault(fault8) gives []" with
      store := classStore (seen "script.Sub") true 1024 },
    -- What the caller holds is released behind the error.
    { strike "script.Kept" [reply 0 [.fault 3], rel] "rt.fail.BindingTerminated(site); value.drop[script.Hit](ref1@1:script.Kept) => fault(fault3) gives []" with
      store := classStore (seen "script.Kept") false },
    -- The script goes while the first of two calls runs: that call ends as it does, and the next one fails.
    run "script.A.func.again" "script.Kept" [endedIn "script.Kept", reply 0 [.fault 3], rel]
      "test.note(4); rt.fail.BindingTerminated(site); value.drop[script.Hit](ref1@1:script.Kept) => fault(fault3) gives []" ]
where
  /-- A reply that leaves the binding ended, in the order of the storages. -/
  endedIn (cls : String) : Input :=
    .reply 0 [] (({} : Store).insert (0, [seen cls]) (.bool false) |>.insert (1, [seen cls]) (.bool false) |>.insert (2, []) (.int 0))

/-- What the check refuses beside the entries of `by-class.e`. A receiver is seen as the slot's
class first, and what it rests on stays held. -/
def classRejects : List (String × String × String) := [
  ("dispatch on another type", "dispatch script.Hit.self.hurt: a value has the wrong type", "
    contract g(Ctx, script.Base) -> (int) ctx sync { ok fault }
    g(ctx: Ctx, b: script.Base) -> (int) { return(op[dispatch script.Hit.self.hurt](ctx, b, 1) @ℓ) }"),
  ("dispatch with a context of its own", "dispatch script.Hit.self.hurt: a context other than the run's", "
    contract g(Ctx, Ctx, Unowned[script.Hit]) -> (int) ctx sync { ok fault }
    g(ctx: Ctx, other: Ctx, d: Unowned[script.Hit]) -> (int) { return(op[dispatch script.Hit.self.hurt](other, d, 1) @ℓ) }") ]

/-! `property.e` is `shared-copy.e` with values that a scripted host can write down: a held `Points`
for the array and a number for what is pushed. `Plain.points` is a variable, whose getter gives the
object that is in it. `Line.points` is the engine's, which gives a copy and takes one back. -/

def propertyCases : List RunCase :=
  let run (cls : String) (shares : Bool) (script : List Input) (expect : String) : RunCase :=
    { file := "property.e", entry := "script.A.func.add", args := [.ctx .sync 0, seen cls], script, expect
      store := [(("member.script.Plain.points", [seen cls]), item 7), (("static.script.A.made", []), .int 0),
        (("rt.binding_live.script.Path", [seen cls]), .bool true), (("rt.binding_live.script.Plain", [seen cls]), .bool true),
        (("rt.shares.script.Path.self.points.get", [seen cls]), .bool shares), (("rt.depth", []), .int 0)] }
  [ -- §4.3.2 point 3, shared: the object first, and what is pushed is seen in it, so the setter does not run.
    run "script.Plain" true [left "script.Plain" 0 [item 7], left "script.Plain" 1 [.bool true], rel, rel]
      "load rt.shares.script.Path.self.points.get[obj1@1:script.Plain]=Full(true); load member.script.Plain.points[obj1@1:script.Plain]=Full(ref7); value.copy[Points](ref7); load static.script.A.made[]=Full(0); swap static.script.A.made[]:1<-Full(0); load static.script.A.made[]=Full(1); test.push(ref7, 1); value.drop[Points](ref7); value.drop[script.Path](obj1@1:script.Plain) => ok() gives []",
    -- Copied: the getter waits for the arguments, and the setter takes the changed copy.
    run "script.Line" false [left "script.Line" 1 [item 8], left "script.Line" 1 [.bool true], rel, rel, rel]
      "load rt.shares.script.Path.self.points.get[obj1@1:script.Line]=Full(false); load static.script.A.made[]=Full(0); swap static.script.A.made[]:1<-Full(0); load static.script.A.made[]=Full(1); test.line_points(obj1@1:script.Line); test.push(ref8, 1); test.set_line_points(obj1@1:script.Line, ref8); value.drop[Points](ref8); value.drop[script.Path](obj1@1:script.Line) => ok() gives []",
    -- The script goes while the getter runs. The setter is not entered, so the caller still holds the
    -- copy that it was to take, and releases it first.
    run "script.Line" false [left "script.Line" 1 [item 8] false, left "script.Line" 1 [.bool true] false, reply 0 [.fault 3], rel, rel]
      "load rt.shares.script.Path.self.points.get[obj1@1:script.Line]=Full(false); load static.script.A.made[]=Full(0); swap static.script.A.made[]:1<-Full(0); load static.script.A.made[]=Full(1); test.line_points(obj1@1:script.Line); test.push(ref8, 1); rt.fail.BindingTerminated(site); value.drop[Points](ref8); value.drop[script.Path](obj1@1:script.Line) => fault(fault3) gives []" ]
where
  /-- A reply that leaves `made` at `n` and the binding as `live` says, in the order of the storages. -/
  left (cls : String) (n : Int64) (vs : List Value) (live : Bool := true) : Input :=
    .reply 0 vs (({} : Store).insert (1, []) (.int n) |>.insert (2, [seen cls]) (.bool live) |>.insert (5, []) (.int 0))

/-! `shared-copy.e` changes a property that it knows from an interface. Behind it stand a class
whose `points` is a variable, and one whose `points` belongs to the engine, which gives a copy
and takes one back. Its two cases run on these. -/

def sharedRows : String := "
  type script.B.Plain = class extends Object bound implements [script.Shared.Path]
  type script.B.Line = class extends Object bound implements [script.Shared.Path]
  storage member.script.B.Plain.points(script.B.Plain): PackedVector2Array shared empty SlotEmpty
  request value.copy[PackedVector2Array](PackedVector2Array) borrow [0] { done(PackedVector2Array) }
  request line.points(script.B.Line) { done(PackedVector2Array) }
  request line.set_points(script.B.Line, PackedVector2Array) borrow [1] { done() }
  contract script.B.Plain.var.points.get(Ctx, script.B.Plain) -> (PackedVector2Array) delta 1 { ok fault stop }
  contract script.B.Plain.var.points.set(Ctx, script.B.Plain, PackedVector2Array) -> () delta 1 { ok fault stop }
  contract script.B.Line.var.points.get(Ctx, script.B.Line) -> (PackedVector2Array) delta 1 { ok fault stop }
  contract script.B.Line.var.points.set(Ctx, script.B.Line, PackedVector2Array) -> () delta 1 { ok fault stop }
  impl script.B.Plain: script.Shared.Path.self.points.get = script.B.Plain.var.points.get
  impl script.B.Plain: script.Shared.Path.self.points.set = script.B.Plain.var.points.set
  impl script.B.Line: script.Shared.Path.self.points.get = script.B.Line.var.points.get
  impl script.B.Line: script.Shared.Path.self.points.set = script.B.Line.var.points.set
  script.B.Plain.var.points.get(ctx: Ctx, self: script.B.Plain) -> (PackedVector2Array) {
    return(op[ask value.copy[PackedVector2Array]](op[load member.script.B.Plain.points](self) @ℓ) @ℓ)
  }
  script.B.Plain.var.points.set(ctx: Ctx, self: script.B.Plain, new: PackedVector2Array) -> () {
    scope s { seq(op[swapIn member.script.B.Plain.points](self, new) @ℓ, values()) }
  }
  script.B.Line.var.points.get(ctx: Ctx, self: script.B.Line) -> (PackedVector2Array) {
    return(op[ask line.points](self) @ℓ)
  }
  script.B.Line.var.points.set(ctx: Ctx, self: script.B.Line, new: PackedVector2Array) -> () {
    scope s { seq(op[ask line.set_points](self, new) @ℓ, values()) }
  }"

def sharedCases : List RunCase :=
  let case_ (cls : String) (shares : Bool) (script : List Input) (expect : String) : RunCase :=
    { file := "shared-copy.e", entry := "script.A.func.add", args := [.ctx .sync 0, seen cls], script, expect
      store := [(("rt.binding_live.script.Shared.Path", [seen cls]), .bool true), (("rt.shares.script.Shared.Path.self.points.get", [seen cls]), .bool shares),
        (("static.script.A.made", []), .int 0), (("rt.depth", []), .int 0), (("member.script.B.Plain.points", [seen cls]), .handle 7)] }
  -- §4.3.2 point 3, shared: the array first, and what is pushed is seen in it, so the setter does not run.
  [ case_ "script.B.Plain" true [left "script.B.Plain" 0 [.handle 8], reply 0 [.bool true], rel, rel]
      "load rt.shares.script.Shared.Path.self.points.get[obj1@1:script.B.Plain]=Full(true); load member.script.B.Plain.points[obj1@1:script.B.Plain]=Full(#7); value.copy[PackedVector2Array](#7); load static.script.A.made[]=Full(0); swap static.script.A.made[]:1<-Full(0); packed.push[PackedVector2Array](#8, Vector2{}); value.drop[PackedVector2Array](#8); value.drop[script.Shared.Path](obj1@1:script.B.Plain) => ok() gives []",
    -- Copied: the getter waits for the arguments, and the setter takes the changed copy.
    case_ "script.B.Line" false [left "script.B.Line" 1 [.handle 8], left "script.B.Line" 1 [.bool true], rel, rel, rel]
      "load rt.shares.script.Shared.Path.self.points.get[obj1@1:script.B.Line]=Full(false); load static.script.A.made[]=Full(0); swap static.script.A.made[]:1<-Full(0); line.points(obj1@1:script.B.Line); packed.push[PackedVector2Array](#8, Vector2{}); line.set_points(obj1@1:script.B.Line, #8); value.drop[PackedVector2Array](#8); value.drop[script.Shared.Path](obj1@1:script.B.Line) => ok() gives []" ]
where
  /-- A reply that leaves the call possible and `made` at `n`, in the order of the storages. -/
  left (cls : String) (n : Int64) (vs : List Value) : Input :=
    .reply 0 vs (({} : Store).insert (0, [seen cls]) (.bool true) |>.insert (2, []) (.int n) |>.insert (3, []) (.int 0))

/-- Programs the Core-E check rejects, with the rule they break. -/
def rejectCases : List (String × String) := [
  ("reject/alias.e", "y is not defined here"),
  ("reject/alias-replace.e", "a0 is not defined here"),
  ("reject/await.e", "await outside a task body"),
  -- Only a task body sleeps (§8.2.3 point 5): a run-only entry that is not final cannot wait.
  ("reject/await-callee.e", "await outside a task body"),
  ("reject/heldat.e", "a0 is not defined here"),
  -- A holding has one place (§8.2.1): two `at x` parameters of one definition would share x's.
  ("reject/heldat-twice.e", "two parameters take over the same holding"),
  -- The stop self-check of run(t) stops the entry (§8.2.3 point 5), which needs a stop exit.
  ("reject/plan-stop.e", "the contract has no stop exit"),
  -- A moved name is not used again (§8.2.1): an operand read before a later one moved its holding.
  ("reject/stale.e", "an operand is used after its holding moved or its loan ended"),
  ("reject/stale-join.e", "an operand is used after its holding moved or its loan ended"),
  ("reject/heldat-literal.e", "held at y: it carries no holding"),
  ("reject/literal.e", "literal CoreK.Lit.none outside the subset"),
  ("reject/merge.e", "paths merge with other results or holdings"),
  ("reject/merge-move.e", "paths merge with other results or holdings"),
  -- A precondition's error needs a request that raises it, and that request no check of its own.
  ("reject/pre-raiser.e", "no request raises Gone"),
  ("reject/pre-loud-raiser.e", "sigma/fails in rt.fail.Gone: a request that raises an error takes its site, has one error reply and no precondition"),
  -- Full(n) and case b move the holding; n and b are not used after (hole ledger N2).
  ("reject/moved-full.e", "n is not defined here"),
  ("reject/moved-case.e", "b is not defined here"),
  ("reject/replace-literal.e", "replace: x carries no holding"),
  ("reject/replace-taken.e", "replace: a0 lost its holding"),
  ("reject/replace-type.e", "replace: the new value has another type than a0"),
  ("reject/reuse.e", "a0 is not defined here"),
  ("reject/sibling.e", "the jump arrives with other holdings than its join"),
  ("reject/shadow.e", "k shadows a variable in scope"),
  ("reject/take.e", "o is not defined here"),
  ("reject/view.e", "view: the value's type is not below it, or carries a holding that would be lost"),
  ("reject/view-dictionary.e", "view: the value's type is not below it, or carries a holding that would be lost"),
  ("reject/view-items.e", "view: the value's type is not below it, or carries a holding that would be lost"),
  ("reject/view-drops.e", "view: the value's type is not below it, or carries a holding that would be lost"),
  ("reject/unowned-taken.e", "eat takes the holding that another argument rests on"),
  ("reject/unowned-late.e", "an operand is used after its holding moved or its loan ended"),
  ("reject/unowned-jump.e", "a jump argument rests on a holding, which the parameter would not show"),
  ("reject/unowned-return.e", "sigma/borrow in f: only an input is borrowed, and only as &A, and no result is an Unowned"),
  ("reject/unowned-merge.e", "a result rests on a holding, which it would not show where the paths merge"),
  ("reject/unowned-chain.e", "an operand is used after its holding moved or its loan ended"),
  ("reject/unowned-up.e", "view: the value's type is not below it, or carries a holding that would be lost"),
  ("reject/unowned-lend.e", "ask use: a value has the wrong type"),
  -- What a slot lends ends with the next request, `swap` or release, on any way to where it is used.
  ("reject/loan-operand.e", "an operand is used after its holding moved or its loan ended"),
  ("reject/loan-name.e", "w is not defined here"),
  ("reject/loan-way.e", "w is not defined here"),
  ("reject/loan-swap.e", "w is not defined here"),
  ("reject/loan-release.e", "w is not defined here"),
  ("reject/loan-jump.e", "w is not defined here"),
  ("reject/direct-final.e", "direct body: a final entry is not entered by a call"),
  ("reject/direct-ctx.e", "direct task: it does not accept every context this entry runs in"),
  ("reject/direct-other-ctx.e", "direct task: a context other than the run's"),
  -- helper may run in sync(i), which never stops, so its stop reply cannot end it by stop.
  ("reject/direct-stop.e", "a stop where the context may be sync(i)")
]

def rejects (file msg : String) : IO Bool := do
  let path := fixtureDir / file
  let .ok p := CoreE.parse (← IO.FS.readFile path) | report false path "does not parse"
  match checkE p with
  | .ok () => report false path "accepted"
  | .error e => report (e == msg) path e

/-! ## Agreement between Core-E checking and Core-K admission -/

-- Text inserts builtin types and derives join modes. Build the three programs
-- that omit one of these directly.
private def missingReason : EProgram :=
  let c : Contract := {
    name := "f", typeParams := #[], inputs := #[1], outputs := #[],
    ctxs := [.run], final := true, delta := none, version := none,
    exits := #[{ kind := .ok }, { kind := .stop }] }
  let e : EEntry := {
    name := "f", params := [(0, 1)], outputs := [],
    body := .seq (.await (.atom (.var 0)) .none) (.ret []), vars := #["t"], labels := #[] }
  { sigma := { types := #[.tuple #[], .named "Ticket" #[0]], typeDecls := #[], storages := #[],
               requests := #[], contracts := #[c], entries := #[] }, entries := #[e] }

private def missingFault : EProgram :=
  let g : Contract := {
    name := "g", typeParams := #[], inputs := #[], outputs := #[],
    ctxs := [.sync], delta := none, version := none,
    exits := #[{ kind := .ok }, { kind := .fault }] }
  let eg : EEntry := { name := "g", params := [], outputs := [], body := .ret [], vars := #[], labels := #[] }
  let ef := { eg with name := "f", body := .seq (.op (.direct 0) [] .none) (.ret []) }
  { sigma := { types := #[], typeDecls := #[], storages := #[], requests := #[],
               contracts := #[g, { g with name := "f" }], entries := #[] }, entries := #[eg, ef] }

private def missingHold : EProgram :=
  let r : Request := {
    name := "rel", params := #[0], take := #[0], borrows := #[], yields := false,
    releases := true, replies := #[{ tag := "ok", payload := #[], kind := .normal }] }
  let c : Contract := {
    name := "f", typeParams := #[], inputs := #[], outputs := #[],
    ctxs := [.sync], delta := none, version := none,
    exits := #[{ kind := .ok }] }
  let e : EEntry := {
    name := "f", params := [], outputs := [],
    body := .join [(0, [(0, 0, .none)], .ret [])] (.ret []), vars := #["y"], labels := #["j"] }
  { sigma := { types := #[.named "A" #[]], typeDecls := #[.cls "A" none #[] false #[] #[]], storages := #[],
               requests := #[r], contracts := #[c], entries := #[] }, entries := #[e] }

private def badVars : EProgram :=
  let c : Contract := {
    name := "f", typeParams := #[], inputs := #[0], outputs := #[],
    ctxs := [.sync], delta := none, version := none,
    exits := #[{ kind := .ok }] }
  let e : EEntry := {
    name := "f", params := [(0, 0)], outputs := [],
    body := .ret [], vars := #[], labels := #[] }
  { sigma := { types := #[.named "int" #[]], typeDecls := #[], storages := #[],
               requests := #[], contracts := #[c], entries := #[] }, entries := #[e] }

private def scalingChain (n : Nat) : EProgram := Id.run do
  let c : Contract := {
    name := "chain", typeParams := #[], inputs := #[0], outputs := #[0],
    ctxs := [.sync], delta := none, version := none,
    exits := #[{ kind := .ok }] }
  let mut body : Expr := .ret [.atom (.var (UInt32.ofNat n))]
  for k in [0:n] do
    let i := n - 1 - k
    body := .let_ [UInt32.ofNat (i + 1)]
      (.op (.prim .addInt) [.atom (.var (UInt32.ofNat i)), .atom (.lit (.int 1))] .none)
      body
  let vars := (Array.range (n + 1)).map fun i => s!"x{i}"
  let e : EEntry := {
    name := "chain", params := [(0, 0)], outputs := [0],
    body, vars, labels := #[] }
  return { sigma := { types := #[.named "int" #[], .named "bool" #[]], typeDecls := #[], storages := #[],
                      requests := #[], contracts := #[c], entries := #[] }, entries := #[e] }

private structure AdmissionCase where
  label : String
  input : Except String EProgram
  accept : Bool := false
  expectError : Option String := none

private def admissionCases : List AdmissionCase := [
  { label := "A result preserves the type of a task it carries", input := CoreE.parse "
    type Task[R] = class
    type Result[T, E] = { Ok(T), Err(E) }
    request drop[Result[Task[int], int]](Result[Task[int], int]) take [0] releases { done() }
    request drop[Result[Task[String], int]](Result[Task[String], int]) take [0] releases { done() }
    contract see(Result[Task[int], int]) -> (Result[Task[String], int]) { ok }
    see(a: Result[Task[int], int]) -> (Result[Task[String], int]) {
        op[view Result[Task[String], int]](a) @see#func_1
    }", expectError := some "view: the value's type is not below it, or carries a holding that would be lost" },
  { label := "A view widens corresponding alternatives, including nested ones", accept := true, input := CoreE.parse "
    type Node = class
    type Leaf = class extends Node
    type Option[T] = { None(), Some(T) }
    type Result[T, E] = { Ok(T), Err(E) }
    type Settled[R] = { Finished(R), Cancelled(CancelReason) }
    type CancelReason = enum { RESET = 0, STOP = 1 }
    contract see(Result[Leaf?, Settled[Leaf]]) -> (Result[Node?, Settled[Node]]) { ok }
    see(a: Result[Leaf?, Settled[Leaf]]) -> (Result[Node?, Settled[Node]]) {
        op[view Result[Node?, Settled[Node]]](a) @see#func_1
    }" },
  { label := "Gap 1 duplicate entries", input := CoreE.parse "
    contract f() -> () { ok }
    f() -> () { return() }
    f() -> () { return() }" },
  { label := "Gap 3 ask takes a borrowed argument", input := CoreE.parse "
    type A = class
    request rel(A) take [0] releases { ok() }
    request use2(A, A) take [0] borrow [1] { ok() }
    contract f(A) -> () { ok }
    f(x: A) -> () { seq(op[ask use2](x, x) @ℓ, return()) }" },
  { label := "Gap 4a nested Empty", input := CoreE.parse "
    contract f() -> () { ok }
    f() -> () { seq(op[Empty[Empty+int]]() @ℓ, return()) }" },
  { label := "Gap 4b nested Full", input := CoreE.parse "
    contract f() -> () { ok }
    f() -> () { seq(op[Full[Empty+int]](op[Empty[int]]() @ℓ) @ℓ, return()) }" },
  { label := "Gap 5a carry Full of a borrow", input := CoreE.parse "
    type A = class
    contract f(&A, bool) -> () { ok }
    f(p: &A, b: bool) -> () {
      let (y) = op[Full[&A]](p) @ℓ in
      case b {
        false() -> seq(y, return())
        true() -> return()
      }
    }" },
  { label := "Gap 5b unpack Full of a borrow", input := CoreE.parse "
    type A = class
    contract f(&A) -> () { ok }
    f(p: &A) -> () {
      let (y) = op[Full[&A]](p) @ℓ in
      case y {
        Empty() -> return()
        Full(z) -> return()
      }
    }" },
  { label := "Gap 5c carry Empty of a borrow", input := CoreE.parse "
    type A = class
    contract f(bool) -> () { ok }
    f(b: bool) -> () {
      let (y) = op[Empty[&A]]() @ℓ in
      case b {
        false() -> seq(y, return())
        true() -> return()
      }
    }" },
  { label := "Gap 6a values moves a merged operand", input := CoreE.parse "
    type A = class
    storage slot() : A
    request rel(A) take [0] releases { ok() }
    contract f(A, bool) -> (Empty+A) { ok }
    f(x: A, b: bool) -> (Empty+A) {
      let (a, old) = values(x, op[swapIn slot](x) @ℓ) in
      seq(
        case b {
          false() -> a
          true() -> a
        },
        return(old)
      )
    }" },
  { label := "Gap 6b values consumes an option in a case", input := CoreE.parse "
    type A = class
    storage slot() : A
    request rel(A) take [0] releases { ok() }
    contract f(A) -> (Empty+A) { ok }
    f(x: A) -> (Empty+A) {
      let (y) = op[Full[A]](x) @ℓ in
      let (a, old) = values(y, case y {
        Empty() -> op[Empty[A]]() @ℓ
        Full(z) -> op[swapIn slot](z) @ℓ
      }) in
      case a {
        Empty() -> return(old)
        Full(w) -> return(old)
      }
    }" },
  { label := "Gap 6c values consumes an option across ask", input := CoreE.parse "
    type A = class
    request rel(A) take [0] releases { ok() }
    request consume(Empty+A) take [0] { ok(int) }
    contract f(Empty+A) -> (int) { ok }
    f(y: Empty+A) -> (int) {
      let (a, n) = values(y, op[ask consume](y) @ℓ) in
      case a {
        Empty() -> return(n)
        Full(w) -> return(n)
      }
    }" },
  { label := "Gap 7a non-owning join parameter takes a holding", input := CoreE.parse "
    type A = class
    request rel(A) take [0] releases { ok() }
    contract f(A) -> () final { ok }
    f(x: A) -> () {
      join {
        j(y: int at x) = return()
      } in
      return()
    }" },
  { label := "Gap 7b owning join parameter has no holding", input := .ok missingHold },
  { label := "Gap 8a optional cleanup on planned stop", accept := true, input := CoreE.parse "
    type A = class
    type Task = class
    storage rt.task_plan(Task) : Reason ro
    request rel(A) take [0] releases { ok() }
    contract f(Ctx, Empty+A) -> () ctx sync run { ok stop }
    f(ctx: Ctx, x: Empty+A) -> () { return() }" },
  { label := "Gap 8b optional cleanup on direct stop", accept := true, input := CoreE.parse "
    type Task[R] = class
    type A = class
    request rel(A) take [0] releases { ok() }
    contract g(Ctx) -> () ctx sync run { ok stop }
    contract f(Ctx, Empty+A) -> () ctx sync run { ok stop }
    g(ctx: Ctx) -> () { return() }
    f(ctx: Ctx, x: Empty+A) -> () { seq(op[direct g](ctx) @ℓ, return()) }" },
  { label := "Gap 9a unrelated locator class", input := CoreE.parse "
    type A = class
    type B = class
    storage ro(B) : bool ro
    request err(Site) fails Bad { fail(Fault) fault }
    request req(A) pre @ro(#0) else Bad { ok() }
    contract f(A) -> () { ok fault }
    f(a: A) -> () { seq(op[ask req](a) @ℓ, return()) }" },
  { label := "Gap 9b borrow of a derived locator class", input := CoreE.parse "
    type B = class
    type A = class extends B
    storage ro(B) : bool ro
    request err(Site) fails Bad { fail(Fault) fault }
    request req(A) borrow [0] pre @ro(#0) else Bad { ok() }
    contract f(&A) -> () { ok fault }
    f(x: &A) -> () { seq(op[ask req](x) @ℓ, return()) }" },
  { label := "Gap 10a plan locator", input := CoreE.parse "
    type Task = class
    storage rt.task_plan(int) : Reason ro
    contract f(Ctx) -> () ctx sync run { ok stop }
    f(ctx: Ctx) -> () { return() }" },
  { label := "Gap 10b plan content", input := CoreE.parse "
    type Task = class
    storage rt.task_plan(Task) : int ro
    contract f(Ctx) -> () ctx sync run { ok stop }
    f(ctx: Ctx) -> () { return() }" },
  { label := "Gap 10c Task is a sum", input := CoreE.parse "
    type Task = int
    storage rt.task_plan(int) : Reason ro
    contract f(Ctx) -> () ctx sync run { ok stop }
    f(ctx: Ctx) -> () { return() }" },
  { label := "Gap 11a await without Reason", input := .ok missingReason },
  { label := "Gap 11b direct call without Fault", input := .ok missingFault },
  { label := "dupctx duplicate entry parameter",
    expectError := some "f: duplicate parameter variable",
    input := CoreE.parse "
    type Task[R] = class
    contract f(Ctx, Ctx) -> () ctx sync run { ok stop }
    f(c: Ctx, c: Ctx) -> () { return() }" },
  { label := "bad-vars parameter variable out of range",
    expectError := some "f: parameter variable out of range",
    input := .ok badVars },
  { label := "scaling 500-stmt let chain", accept := true, input := .ok (scalingChain 500) },
  -- Operations without a lowering are refused where they stand, by name.
  { label := "type undeclared", expectError := some "type: the type of its description is not declared", input := CoreE.parse "
    contract f(int) -> (int) { ok }
    f(n: int) -> (int) { seq(op[type int]() @ℓ, n) }" },
  { label := "pending value", expectError := some "a call of a function value has no lowering yet", input := CoreE.parse "
    contract f(int) -> (int) { ok }
    f(n: int) -> (int) { op[value](n) @ℓ }" },
  { label := "pending direct of another unit's entry",
    expectError := some "a call of another unit's entry has no lowering yet", input := CoreE.parse "
    contract g(int) -> (int) { ok }
    contract f(int) -> (int) { ok }
    f(n: int) -> (int) { op[direct g](n) @ℓ }" }
]

/-- A parameter whose type may carry a holding is taken or lent (§8.2.2). In a
row of the library `T` stands for any type, one with a holding too. -/
def libraryRows (path : System.FilePath) : IO Bool := do
  let .ok p := CoreE.parse (← IO.FS.readFile path) | report false path "does not parse"
  let s := p.sigma
  for r in s.requests do
    for (t, j) in r.params.toList.zipIdx do
      let j := UInt32.ofNat j
      if s.owns t && !r.take.contains j && !r.borrows.contains j then
        return ← report false path s!"{r.name} neither takes nor borrows argument {j}"
  report true path "each argument with a holding is taken or lent"

/-- The programs of `pending/` use what the whole language needs. Until it is
implemented the check refuses them by the first form or name that it does not
know, and never lowers one. -/
def pending (path : System.FilePath) : IO Bool := do
  let .ok p := CoreE.parse (← IO.FS.readFile path) | report false path "does not parse"
  match checkE p with
  | .ok () => report false path "accepted, though it belongs to pending/"
  | .error e =>
    let known := ["subset/pending", "subset/storage", "no release request for a holding",
      "a call of another unit's entry has no lowering yet", "a call at type arguments has no lowering yet"]
    let pending := match path.fileName with
      | some "closure.e" => e == "a call of a function value has no lowering yet"
      | some "upcast.e" | some "upcast-held.e" | some "upcast-mixed.e" =>
        e == "view: the value's type is not below it, or carries a holding that would be lost"
      | _ => known.any fun k => e.startsWith k
    report pending path s!"refused: {e}"

private def checkAdmission (c : AdmissionCase) : IO Bool := do
  let .ok p := c.input | report false c.label "does not parse"
  match checkE p with
  | .error e =>
    let ok := !c.accept && c.expectError.all (· == e)
    report ok c.label s!"Core-E rejected: {e}"
  | .ok () =>
    if !c.accept then return ← report false c.label "Core-E accepted"
    match CoreK.check (lowerE p) with
    | .error v => report false c.label v.show
    | .ok () => report true c.label "accepted and admitted"

def main (args : List String) : IO UInt32 := do
  if let ["fmt", src, dst] := args then return ← format CoreE.parse CoreE.EProgram.print src dst
  if let ["lower", src] := args then return ← lowerFile src
  let trips := roundTrip CoreE.parse CoreE.EProgram.print (·.sigma.types)
  let mut total := 0
  let mut failed := 0
  for f in ← files fixtureDir "e" do
    total := total + 1
    unless (← trips f) && (← admitted f) do failed := failed + 1
  for f in ← files (fixtureDir / "reject") "e" do
    total := total + 1
    unless ← trips f do failed := failed + 1
  for f in ← files (fixtureDir / "pending") "e" do
    total := total + 1
    unless (← trips f) && (← pending f) do failed := failed + 1
  let library : System.FilePath := ".." / "src" / "ops" / "library.e"
  total := total + 2
  unless (← trips library) && (← pending library) do failed := failed + 1
  unless ← libraryRows library do failed := failed + 1
  for (f, msg) in rejectCases do
    total := total + 1
    unless ← rejects f msg do failed := failed + 1
  for c in admissionCases do
    total := total + 1
    unless ← checkAdmission c do failed := failed + 1
  let classes ← IO.FS.readFile (fixtureDir / "by-class.e")
  for (label, e, more) in classRejects do
    total := total + 1
    unless ← checkAdmission { label, expectError := some e, input := CoreE.parse (classes ++ more) } do failed := failed + 1
  for (f, en, q) in uncheckedCases do
    total := total + 1
    unless ← unchecked f en q do failed := failed + 1
  for c in runCases ++ classCases ++ propertyCases do
    total := total + 1
    unless ← runBoth c do failed := failed + 1
  let shared := (← IO.FS.readFile (fixtureDir / "shared-copy.e")) ++ sharedRows
  for c in sharedCases do
    total := total + 1
    unless ← runText c shared do failed := failed + 1
  IO.println s!"{total - failed}/{total} passed"
  return if failed == 0 then 0 else 1
