type Object = class
type Node = class extends Object
type script.Base = class extends Node bound
type script.C = class extends script.Base bound
storage rt.binding_live.script.C(script.C): bool ro shared empty BindingTerminated
storage member.script.C.n(script.C): int shared pre @rt.binding_live.script.C(#0) else BindingTerminated empty SlotEmpty
