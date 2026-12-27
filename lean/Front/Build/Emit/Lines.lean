module

public import CoreK.Text
public import KArtifact.Codec

public section

/- The table of lines beside an artifact, in the form that src/exec/lines.h tells and
src/exec/lines.cpp reads. -/

namespace Front.Build.Emit.Lines

structure Row where
  piece : String
  node  : UInt32
  /-- From 1 on, or 0 for the node and for the name that it writes. -/
  op    : UInt32
  line  : UInt32

def Row.of : CoreK.Loc × UInt32 → Option Row
  | (.none, _) => none
  | (.code decl role spot, line) =>
    let (node, op) := match spot with
      | .node id | .name id => (id, 0)
      | .operator id i => (id, i + 1)
    some { piece := s!"{decl}#{(role.map CoreK.Role.show).getD "decl"}", node, op, line }

def Row.same (a b : Row) : Bool := a.piece == b.piece && a.node == b.node && a.op == b.op

def Row.before (a b : Row) : Bool :=
  if a.piece == b.piece then if a.node == b.node then a.op ≤ b.op else a.node < b.node else a.piece < b.piece

def text (out : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  let out := KArtifact.pushWord out (.ofNat bytes.size) ++ bytes
  (List.range ((4 - bytes.size % 4) % 4)).foldl (fun out _ => out.push 0) out

/-- `hash` is the `body_hash` of the artifact. -/
def table (hash : UInt64) (places : List (CoreK.Loc × UInt32)) : ByteArray :=
  let rows := ((places.filterMap Row.of).mergeSort Row.before).foldr (init := []) fun r rows =>
    match rows with
    | next :: _ => if r.same next then rows else r :: rows
    | [] => [r]
  let pieces := rows.splitBy fun a b => a.piece == b.piece
  let word := KArtifact.pushWord
  pieces.foldl (init := word (KArtifact.pushU64 .empty hash) (.ofNat pieces.length)) fun out rows =>
    rows.foldl (init := word (text out ((rows.head?.map (·.piece)).getD "")) (.ofNat rows.length)) fun out r =>
      word (word (word out r.node) r.op) r.line

end Front.Build.Emit.Lines
