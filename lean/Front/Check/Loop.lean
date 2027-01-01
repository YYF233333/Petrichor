module

public import Front.Check.Meet
public import Front.Check.Local

public section

namespace Check
open Types CoreK Out
open Front (DeclView)

namespace Flow

instance (k : FlowKey) : DecidableEq k.Val :=
  match k with
  | .live | .empty _ => inferInstanceAs (DecidableEq Bool)
  | .shown _ | .rest => inferInstanceAs (DecidableEq (Option Shown))
  | .held _ => inferInstanceAs (DecidableEq Trace)

def paths (f g : Flow) : List Path := f.shown.map (·.path) ++ g.shown.map (·.path)
def width (f g : Flow) : Nat := max f.now.size g.now.size

def keys (f g : Flow) : List FlowKey :=
  .live :: .rest :: (List.range (width f g)).flatMap (fun x => [.empty x, .held x]) ++ (paths f g).map .shown

def sameKnown {α : Type} [DecidableEq α] (a b : Known α) : Bool :=
  match a, b with
  | .ok a, .ok b => a = b
  | .error _, .error _ => true
  | _, _ => false

def same (f g : Flow) : Bool := (keys f g).all fun k => sameKnown (f.at_ k) (g.at_ k)

end Flow

namespace Loop

def go (again : Way) (meet : DeclView → St → List Flow → Flow) (m : Step)
    (v : DeclView) (s : St) : Nat → Flow → St
  | 0, h => m.run v { s with flow := h }
  | fuel + 1, h =>
    let p := m.run v { s with flow := h }
    let back := meet v p (s.flow :: p.to again)
    if h.same back then p else go again meet m v s fuel back

end Loop

def Cx.loops (c : Cx) (n : UInt32) (again : Way) (m : Step) : Step :=
  c.region ⟨n, .out⟩ <| .counted fun k =>
    let meet := Meet.flow c.Δ k
    { run := fun v s =>
        let fuel := s.flow.shown.length * 32 + s.flow.now.size * 4 + 32
        (Loop.go again meet m v s fuel s.flow).without again }

end Check
