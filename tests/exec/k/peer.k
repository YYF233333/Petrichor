type Object = class
type Node = class extends Object
type script.Peer = class extends Node
type Task[R] = class
storage member.script.Peer.n(script.Peer): int shared pre @rt.binding_live(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live(script.Peer): bool ro shared
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request engine.call.Object.notification(Object, int, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request task.wait_signal.Node.ready(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request task.start.script.Peer.watch(Ctx, script.Peer, Object, Node) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Peer) borrow [0, 1] { done() failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Peer.init.n(Ctx, script.Peer) -> (int) delta 1 { ok fault stop }
contract script.Peer.create(Ctx, script.Peer) -> () ctx sync final { ok fault }
contract script.Peer.poke(Ctx, script.Peer, Object) -> (int) delta 1 { ok fault stop }
contract script.Peer.host.poke(Ctx, script.Peer, Object) -> (int) ctx sync final { ok fault }
contract script.Peer.ping(Ctx, script.Peer, Object, Object) -> () delta 1 { ok fault stop }
contract script.Peer.host.ping(Ctx, script.Peer, Object, Object) -> () ctx sync final { ok fault }
contract script.Peer.watch(Ctx, script.Peer, Object, Node) -> () ctx run final { ok fault stop }
contract script.Peer.start_watch(Ctx, script.Peer, Object, Node) -> () delta 1 { ok fault stop }
contract script.Peer.host.start_watch(Ctx, script.Peer, Object, Node) -> () ctx sync final { ok fault }
contract script.Peer.dive(Ctx, script.Peer, int, Object) -> () delta 1 { ok fault stop }
contract script.Peer.host.dive(Ctx, script.Peer, int, Object) -> () ctx sync final { ok fault }
block script.Peer.create ok1 uses [ctx_0, self_1]
block script.Peer.create bad2 uses [ctx_0, self_1, z_3]
block script.Peer.create ok4 uses [ctx_0, self_1, z_3] facts [@rt.binding_live(self_1)]
block script.Peer.create bad6 uses [ctx_0, self_1]
block script.Peer.create ok8 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Peer.poke ok1 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke got2 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke bad3 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke bad5 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke ok7 uses [ctx_0, self_1, pinger_2] facts [@rt.binding_live(self_1)]
block script.Peer.poke bad8 uses [ctx_0, self_1, pinger_2]
block script.Peer.poke ok10 uses [ctx_0, self_1, pinger_2] facts [@rt.object_alive(pinger_2)]
block script.Peer.host.poke ok1 uses [ctx_0, self_1, pinger_2]
block script.Peer.host.poke bad3 uses [ctx_0, self_1, pinger_2]
block script.Peer.host.poke ok5 uses [ctx_0, self_1, pinger_2] facts [depthOk(@rt.depth())]
block script.Peer.ping ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping ok2 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(other_3)]
block script.Peer.ping bad6 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.ping ok8 uses [ctx_0, self_1, pinger_2, other_3] facts [@rt.object_alive(pinger_2)]
block script.Peer.host.ping ok1 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.host.ping bad3 uses [ctx_0, self_1, pinger_2, other_3]
block script.Peer.host.ping ok5 uses [ctx_0, self_1, pinger_2, other_3] facts [depthOk(@rt.depth())]
block script.Peer.watch ok1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch waiting2 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch woke3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch bad6 uses [ctx_0, self_1, pinger_2, src_3, t_4]
block script.Peer.watch ok8 uses [ctx_0, self_1, pinger_2, src_3, t_4] facts [@rt.object_alive(t_4)]
block script.Peer.watch bad9 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.watch ok11 uses [ctx_0, self_1, pinger_2, src_3] facts [@rt.object_alive(pinger_2)]
block script.Peer.start_watch started1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch done2 uses [ctx_0, self_1, pinger_2, src_3, t_6]
block script.Peer.start_watch rel3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.start_watch failed4 uses [t_6]
block script.Peer.start_watch rel5 uses [z_8]
block script.Peer.host.start_watch ok1 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.host.start_watch bad3 uses [ctx_0, self_1, pinger_2, src_3]
block script.Peer.host.start_watch ok5 uses [ctx_0, self_1, pinger_2, src_3] facts [depthOk(@rt.depth())]
block script.Peer.dive out1 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive false2 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive ok3 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive bad5 uses [ctx_0, self_1, k_2, target_3, t_5]
block script.Peer.dive ok7 uses [ctx_0, self_1, k_2, target_3, t_5] facts [depthOk(@rt.depth())]
block script.Peer.dive true8 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive ok9 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive bad10 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.dive ok12 uses [ctx_0, self_1, k_2, target_3] facts [@rt.object_alive(target_3)]
block script.Peer.host.dive ok1 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.host.dive bad3 uses [ctx_0, self_1, k_2, target_3]
block script.Peer.host.dive ok5 uses [ctx_0, self_1, k_2, target_3] facts [depthOk(@rt.depth())]

script.Peer.init.n(Ctx, script.Peer) -> (int) {
start0(ctx_0: Ctx, self_1: script.Peer):
    end ok(5)
}

script.Peer.create(Ctx, script.Peer) -> () {
start0(ctx_0: Ctx, self_1: script.Peer):
    ok_12: bool = check depthOk(@rt.depth())
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1(z_3: int):
    ok_7: bool = check @rt.binding_live(self_1)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
bad2():
    ask rt.fail.BindingTerminated(L1_0_5) @L1_0_5 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    old_4: Empty+int = swap member.script.Peer.n(self_1, Full(z_3))
    end ok()
fault5(z_9: Fault):
    end fault(z_9)
bad6():
    ask rt.fail.CallDepth(L1_4_5) @L1_4_5 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    call script.Peer.init.n(ctx_0, self_1) @L1_4_5 {
        ok(y_2) -> ok1(y_2)
        fault(y_8) -> fault5(y_8)
    }
}

script.Peer.poke(Ctx, script.Peer, Object) -> (int) {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object):
    ok_13: bool = check @rt.object_alive(pinger_2)
    case ok_13 {
        false() -> bad8()
        true() -> ok10()
    }
ok1():
    ok_10: bool = check @rt.binding_live(self_1)
    case ok_10 {
        false() -> bad5()
        true() -> ok7()
    }
got2(z_4: int):
    end ok(z_4)
bad3():
    ask rt.fail.SlotEmpty(L2_2_3) @L2_2_3 {
        failed(y_5) -> failed4(y_5)
    }
failed4(z_6: Fault):
    end fault(z_6)
bad5():
    ask rt.fail.BindingTerminated(L2_2_3) @L2_2_3 {
        failed(y_8) -> failed6(y_8)
    }
failed6(z_9: Fault):
    end fault(z_9)
ok7():
    t_3: Empty+int = load member.script.Peer.n(self_1)
    case t_3 {
        Empty() -> bad3()
        Full(o_7) -> got2(o_7)
    }
bad8():
    ask rt.fail.ObjectFreed(L2_0_1) @L2_0_1 {
        failed(y_11) -> failed9(y_11)
    }
failed9(z_12: Fault):
    end fault(z_12)
ok10():
    ask engine.call.Object.notification(pinger_2, 77, false) @L2_0_1 {
        ok() -> ok1()
    }
}

script.Peer.host.poke(Ctx, script.Peer, Object) -> (int) {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object):
    ok_9: bool = check depthOk(@rt.depth())
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_4: int):
    end ok(z_4)
fault2(z_6: Fault):
    end fault(z_6)
bad3():
    ask rt.fail.CallDepth(L3_0_1) @L3_0_1 {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.Peer.poke(ctx_0, self_1, pinger_2) @L3_0_1 {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Peer.ping(Ctx, script.Peer, Object, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, other_3: Object):
    ok_9: bool = check @rt.object_alive(pinger_2)
    case ok_9 {
        false() -> bad6()
        true() -> ok8()
    }
ok1():
    ok_6: bool = check @rt.object_alive(other_3)
    case ok_6 {
        false() -> bad3()
        true() -> ok5()
    }
ok2():
    end ok()
bad3():
    ask rt.fail.ObjectFreed(L4_2_3) @L4_2_3 {
        failed(y_4) -> failed4(y_4)
    }
failed4(z_5: Fault):
    end fault(z_5)
ok5():
    ask engine.call.Object.notification(other_3, 0, false) @L4_2_3 {
        ok() -> ok2()
    }
bad6():
    ask rt.fail.ObjectFreed(L4_0_1) @L4_0_1 {
        failed(y_7) -> failed7(y_7)
    }
failed7(z_8: Fault):
    end fault(z_8)
ok8():
    ask engine.call.Object.notification(pinger_2, 77, false) @L4_0_1 {
        ok() -> ok1()
    }
}

script.Peer.host.ping(Ctx, script.Peer, Object, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, other_3: Object):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(L5_0_1) @L5_0_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.ping(ctx_0, self_1, pinger_2, other_3) @L5_0_1 {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ok_18: bool = check @rt.object_alive(pinger_2)
    case ok_18 {
        false() -> bad9()
        true() -> ok11()
    }
ok1():
    t_4: Object = pure view(src_3)
    ok_15: bool = check @rt.object_alive(t_4)
    case ok_15 {
        false() -> bad6()
        true() -> ok8()
    }
waiting2(z_6: Ticket[()]):
    park z_6 {
        resume(v_9) -> woke3(v_9),
        stop(why_10) -> stopped4(why_10)
    }
woke3(z_7: ()):
    end ok()
stopped4(z_8: Reason):
    end stop(z_8)
failed5(z_12: Fault):
    end fault(z_12)
bad6():
    ask rt.fail.SignalSourceGone(L6_2_3) @L6_2_3 {
        failed(y_13) -> failed7(y_13)
    }
failed7(z_14: Fault):
    end fault(z_14)
ok8():
    ask task.wait_signal.Node.ready(t_4) @L6_2_3 {
        waiting(y_5) -> waiting2(y_5)
        failed(y_11) -> failed5(y_11)
    }
bad9():
    ask rt.fail.ObjectFreed(L6_0_1) @L6_0_1 {
        failed(y_16) -> failed10(y_16)
    }
failed10(z_17: Fault):
    end fault(z_17)
ok11():
    ask engine.call.Object.notification(pinger_2, 77, false) @L6_0_1 {
        ok() -> ok1()
    }
}

script.Peer.start_watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ask task.start.script.Peer.watch(ctx_0, self_1, pinger_2, src_3) @L7_0_3 {
        started(y_4) -> started1(y_4)
        failed(y_9) -> failed6(y_9)
    }
started1(z_5: Task[()]):
    t_6: Task = pure view(z_5)
    ask task.detach(t_6, self_1) @L7_0_7 {
        done() -> done2()
        failed(y_7) -> failed4(y_7)
    }
done2():
    ask task.release(t_6) @ℓ {
        done() -> rel3()
    }
rel3():
    end ok()
failed4(z_8: Fault):
    ask task.release(t_6) @ℓ {
        done() -> rel5()
    }
rel5():
    end fault(z_8)
failed6(z_10: Fault):
    end fault(z_10)
}

script.Peer.host.start_watch(Ctx, script.Peer, Object, Node) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, pinger_2: Object, src_3: Node):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(L8_0_1) @L8_0_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.start_watch(ctx_0, self_1, pinger_2, src_3) @L8_0_1 {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}

script.Peer.dive(Ctx, script.Peer, int, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, k_2: int, target_3: Object):
    t_4: bool = pure eqInt(k_2, 0)
    case t_4 {
        false() -> false2()
        true() -> true8()
    }
out1():
    end ok()
false2():
    t_5: int = pure subInt(k_2, 1)
    ok_10: bool = check depthOk(@rt.depth())
    case ok_10 {
        false() -> bad5()
        true() -> ok7()
    }
ok3():
    jump out1()
fault4(z_7: Fault):
    end fault(z_7)
bad5():
    ask rt.fail.CallDepth(L9_2_4) @L9_2_4 {
        failed(y_8) -> failed6(y_8)
    }
failed6(z_9: Fault):
    end fault(z_9)
ok7():
    call script.Peer.dive(ctx_0, self_1, t_5, target_3) @L9_2_4 {
        ok() -> ok3()
        fault(y_6) -> fault4(y_6)
    }
true8():
    ok_13: bool = check @rt.object_alive(target_3)
    case ok_13 {
        false() -> bad10()
        true() -> ok12()
    }
ok9():
    jump out1()
bad10():
    ask rt.fail.ObjectFreed(L9_1_2) @L9_1_2 {
        failed(y_11) -> failed11(y_11)
    }
failed11(z_12: Fault):
    end fault(z_12)
ok12():
    ask engine.call.Object.notification(target_3, 13, false) @L9_1_2 {
        ok() -> ok9()
    }
}

script.Peer.host.dive(Ctx, script.Peer, int, Object) -> () {
start0(ctx_0: Ctx, self_1: script.Peer, k_2: int, target_3: Object):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(L10_0_1) @L10_0_1 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Peer.dive(ctx_0, self_1, k_2, target_3) @L10_0_1 {
        ok() -> ok1()
        fault(y_4) -> fault2(y_4)
    }
}
