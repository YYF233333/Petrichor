type Object = class
type RefCounted = class extends Object
type script.计数 = class extends RefCounted bound
storage member.script.计数.数量(script.计数): int shared pre @rt.binding_live.script.计数(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.计数(script.计数): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.计数.var.数量(Ctx, script.计数) -> (int) delta 1 { ok fault stop }
contract script.计数.class.new(Ctx, script.计数) -> () ctx sync final { ok fault }
contract script.计数.加(Ctx, script.计数, int) -> (int) delta 1 { ok fault stop }
contract script.计数.extends.加(Ctx, script.计数, int) -> (int) ctx sync final { ok fault }

script.计数.var.数量(上下文: Ctx, 自身: script.计数) -> (int) {
    7
}

script.计数.class.new(上下文: Ctx, 自身: script.计数) -> () {
    scope 初始 {
        seq(
            op[swapIn member.script.计数.数量](自身, op[direct script.计数.var.数量](上下文, 自身) @L1_4_5) @L1_0_5,
            values()
        )
    }
}

script.计数.加(上下文: Ctx, 自身: script.计数, 增量: int) -> (int) {
    seq(
        scope 写 {
            let (旧) = op[load member.script.计数.数量](自身) @L2_0_1 in
            op[swapIn member.script.计数.数量](自身, op[addInt](旧, 增量) @L2_0_2) @L2_0_2
        },
        op[load member.script.计数.数量](自身) @L2_3_4
    )
}

script.计数.extends.加(上下文: Ctx, 自身: script.计数, 增量: int) -> (int) {
    op[direct script.计数.加](上下文, 自身, 增量) @L3_0_1
}
