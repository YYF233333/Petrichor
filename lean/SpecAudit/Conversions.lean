import Types.Dec.Conv
import SpecAudit.Builtins

namespace SpecAudit.Conversions
open Types SpecAudit.Builtins

def widenings : List (Builtin × Builtin) :=
  [(.int, .float), (.string, .stringName), (.string, .nodePath), (.stringName, .string), (.nodePath, .string), (.vector2i, .vector2),
   (.vector3i, .vector3), (.vector4i, .vector4), (.rect2i, .rect2), (.transform2D, .transform3D), (.transform3D, .projection), (.basis, .transform3D)]

def own : Ty := .enum_ (.script ⟨1, 10⟩) []
def other : Ty := .enum_ (.script ⟨1, 11⟩) []
def fields : Ty := .enum_ (.script ⟨1, 12⟩) []
def engine : Ty := .enum_ (.engine none 40) []

def takes (s t : Ty) : Option ConvKind := conv H [] {} s t

#guard pairs.all fun (s, t) =>
  takes (.builtin s) (.builtin t) == if s == t then some .same else if widenings.contains (s, t) then some .widen else none

#guard [own, engine].all fun e => builtins.all fun t =>
  takes e (.builtin t) == if t == .int || t == .float then some .widen else none
#guard [own, engine, fields].all fun e => builtins.all fun s => (takes (.builtin s) e).isNone
#guard builtins.all fun t => (takes fields (.builtin t)).isNone
#guard [own, other, fields, engine].all fun s => [own, other, fields, engine].all fun t => takes s t == if s == t then some .same else none

end SpecAudit.Conversions
