type Task[R] = class
type CanvasItem = class extends Node
type Node = class extends Object
type Node2D = class extends CanvasItem
type Object = class
type Timer = class extends Node
type script.Drift = class extends Node2D bound
storage member.script.Drift.speed(script.Drift): float shared pre @rt.binding_live.script.Drift(#0) else BindingTerminated empty SlotEmpty
storage member.script.Drift.home(script.Drift): Vector2 shared pre @rt.binding_live.script.Drift(#0) else BindingTerminated empty SlotEmpty
storage member.script.Drift.last(script.Drift): float shared pre @rt.binding_live.script.Drift(#0) else BindingTerminated empty SlotEmpty
storage rt.binding_live.script.Drift(script.Drift): bool ro shared empty BindingTerminated
storage rt.object_alive(Object): bool ro shared
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request engine.call.Node2D.set_rotation(Node2D, float) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Node2D.get_rotation(Node2D) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(float) }
request engine.call.Node2D.set_position(Node2D, Vector2) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Node2D.get_position(Node2D) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(Vector2) }
request engine.call.Timer.set_wait_time(Timer, float) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Timer.get_wait_time(Timer) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(float) }
request engine.call.Timer.set_one_shot(Timer, bool) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok() }
request engine.call.Timer.is_one_shot(Timer) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(bool) }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Drift.class.attach(Ctx, script.Drift) -> () ctx sync final { ok fault }
contract script.Drift._process(Ctx, script.Drift, float) -> () delta 1 { ok fault stop }
contract script.Drift.extends._process(Ctx, script.Drift, float) -> () ctx sync final { ok fault }
contract script.Drift.turn(Ctx, script.Drift, float) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.turn(Ctx, script.Drift, float) -> (float) ctx sync final { ok fault }
contract script.Drift.wait(Ctx, script.Drift, Timer, float) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.wait(Ctx, script.Drift, Timer, float) -> (float) ctx sync final { ok fault }
contract script.Drift.one_shot(Ctx, script.Drift, Timer, bool) -> (bool) delta 1 { ok fault stop }
contract script.Drift.extends.one_shot(Ctx, script.Drift, Timer, bool) -> (bool) ctx sync final { ok fault }
contract script.Drift.pace(Ctx, script.Drift) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.pace(Ctx, script.Drift) -> (float) ctx sync final { ok fault }
contract script.Drift.place(Ctx, script.Drift, Vector2) -> (Vector2) delta 1 { ok fault stop }
contract script.Drift.extends.place(Ctx, script.Drift, Vector2) -> (Vector2) ctx sync final { ok fault }
contract script.Drift.same(Ctx, script.Drift, float) -> (float) delta 1 { ok fault stop }
contract script.Drift.extends.same(Ctx, script.Drift, float) -> (float) ctx sync final { ok fault }
block script.Drift.class.attach bad1 uses [ctx_0, self_1]
block script.Drift.class.attach ok3 uses [ctx_0, self_1] facts [@rt.binding_live.script.Drift(self_1)]
block script.Drift.class.attach bad4 uses [ctx_0, self_1]
block script.Drift.class.attach ok6 uses [ctx_0, self_1] facts [@rt.binding_live.script.Drift(self_1)]
block script.Drift._process ok1 uses [ctx_0, self_1, delta_2]
block script.Drift._process bad2 uses [ctx_0, self_1, delta_2, t_4]
block script.Drift._process ok4 uses [ctx_0, self_1, delta_2, t_4] facts [@rt.object_alive(t_4)]
block script.Drift._process bad5 uses [ctx_0, self_1, delta_2]
block script.Drift._process ok7 uses [ctx_0, self_1, delta_2] facts [@rt.binding_live.script.Drift(self_1)]
block script.Drift.extends._process ok1 uses [ctx_0, self_1, delta_2]
block script.Drift.extends._process bad3 uses [ctx_0, self_1, delta_2]
block script.Drift.extends._process ok5 uses [ctx_0, self_1, delta_2] facts [depthOk(@rt.depth())]
block script.Drift.turn ok1 uses [ctx_0, self_1, radians_2]
block script.Drift.turn ok2 uses [ctx_0, self_1, radians_2]
block script.Drift.turn bad3 uses [ctx_0, self_1, radians_2, t_4]
block script.Drift.turn ok5 uses [ctx_0, self_1, radians_2, t_4] facts [@rt.object_alive(t_4)]
block script.Drift.turn bad6 uses [ctx_0, self_1, radians_2, t_3]
block script.Drift.turn ok8 uses [ctx_0, self_1, radians_2, t_3] facts [@rt.object_alive(t_3)]
block script.Drift.extends.turn ok1 uses [ctx_0, self_1, radians_2]
block script.Drift.extends.turn bad3 uses [ctx_0, self_1, radians_2]
block script.Drift.extends.turn ok5 uses [ctx_0, self_1, radians_2] facts [depthOk(@rt.depth())]
block script.Drift.wait ok1 uses [ctx_0, self_1, timer_2, sec_3]
block script.Drift.wait ok2 uses [ctx_0, self_1, timer_2, sec_3]
block script.Drift.wait bad3 uses [ctx_0, self_1, timer_2, sec_3]
block script.Drift.wait ok5 uses [ctx_0, self_1, timer_2, sec_3] facts [@rt.object_alive(timer_2)]
block script.Drift.wait bad6 uses [ctx_0, self_1, timer_2, sec_3]
block script.Drift.wait ok8 uses [ctx_0, self_1, timer_2, sec_3] facts [@rt.object_alive(timer_2)]
block script.Drift.extends.wait ok1 uses [ctx_0, self_1, timer_2, sec_3]
block script.Drift.extends.wait bad3 uses [ctx_0, self_1, timer_2, sec_3]
block script.Drift.extends.wait ok5 uses [ctx_0, self_1, timer_2, sec_3] facts [depthOk(@rt.depth())]
block script.Drift.one_shot ok1 uses [ctx_0, self_1, timer_2, on_3]
block script.Drift.one_shot ok2 uses [ctx_0, self_1, timer_2, on_3]
block script.Drift.one_shot bad3 uses [ctx_0, self_1, timer_2, on_3]
block script.Drift.one_shot ok5 uses [ctx_0, self_1, timer_2, on_3] facts [@rt.object_alive(timer_2)]
block script.Drift.one_shot bad6 uses [ctx_0, self_1, timer_2, on_3]
block script.Drift.one_shot ok8 uses [ctx_0, self_1, timer_2, on_3] facts [@rt.object_alive(timer_2)]
block script.Drift.extends.one_shot ok1 uses [ctx_0, self_1, timer_2, on_3]
block script.Drift.extends.one_shot bad3 uses [ctx_0, self_1, timer_2, on_3]
block script.Drift.extends.one_shot ok5 uses [ctx_0, self_1, timer_2, on_3] facts [depthOk(@rt.depth())]
block script.Drift.extends.same ok1 uses [ctx_0, self_1, x_2]
block script.Drift.extends.same bad3 uses [ctx_0, self_1, x_2]
block script.Drift.extends.same ok5 uses [ctx_0, self_1, x_2] facts [depthOk(@rt.depth())]
block script.Drift.pace got1 uses [ctx_0, self_1]
block script.Drift.pace bad2 uses [ctx_0, self_1]
block script.Drift.pace bad4 uses [ctx_0, self_1]
block script.Drift.pace ok6 uses [ctx_0, self_1] facts [@rt.binding_live.script.Drift(self_1)]
block script.Drift.extends.pace ok1 uses [ctx_0, self_1]
block script.Drift.extends.pace bad3 uses [ctx_0, self_1]
block script.Drift.extends.pace ok5 uses [ctx_0, self_1] facts [depthOk(@rt.depth())]
block script.Drift.place ok1 uses [ctx_0, self_1, to_2]
block script.Drift.place ok2 uses [ctx_0, self_1, to_2]
block script.Drift.place bad3 uses [ctx_0, self_1, to_2, t_5]
block script.Drift.place ok5 uses [ctx_0, self_1, to_2, t_5] facts [@rt.object_alive(t_5)]
block script.Drift.place bad6 uses [ctx_0, self_1, to_2, t_4]
block script.Drift.place ok8 uses [ctx_0, self_1, to_2, t_4] facts [@rt.object_alive(t_4)]
block script.Drift.place bad9 uses [ctx_0, self_1, to_2]
block script.Drift.place ok11 uses [ctx_0, self_1, to_2] facts [@rt.binding_live.script.Drift(self_1)]
block script.Drift.extends.place ok1 uses [ctx_0, self_1, to_2]
block script.Drift.extends.place bad3 uses [ctx_0, self_1, to_2]
block script.Drift.extends.place ok5 uses [ctx_0, self_1, to_2] facts [depthOk(@rt.depth())]

script.Drift.class.attach(Ctx, script.Drift) -> () {
start0(ctx_0: Ctx, self_1: script.Drift):
    ok_9: bool = check @rt.binding_live.script.Drift(self_1)
    case ok_9 {
        false() -> bad4()
        true() -> ok6()
    }
bad1():
    ask rt.fail.BindingTerminated(class#decl_2) @class#decl_2 {
        failed(y_4) -> failed2(y_4)
    }
failed2(z_5: Fault):
    end fault(z_5)
ok3():
    old_3: Empty+float = swap member.script.Drift.last(self_1, Full(0xbff0000000000000))
    end ok()
bad4():
    ask rt.fail.BindingTerminated(class#decl_1) @class#decl_1 {
        failed(y_7) -> failed5(y_7)
    }
failed5(z_8: Fault):
    end fault(z_8)
ok6():
    old_2: Empty+float = swap member.script.Drift.speed(self_1, Full(0x3ff8000000000000))
    ok_6: bool = check @rt.binding_live.script.Drift(self_1)
    case ok_6 {
        false() -> bad1()
        true() -> ok3()
    }
}

script.Drift._process(Ctx, script.Drift, float) -> () {
start0(ctx_0: Ctx, self_1: script.Drift, delta_2: float):
    ok_10: bool = check @rt.binding_live.script.Drift(self_1)
    case ok_10 {
        false() -> bad5()
        true() -> ok7()
    }
ok1():
    end ok()
bad2():
    ask rt.fail.ObjectFreed(_process#func_3) @_process#func_3 {
        failed(y_5) -> failed3(y_5)
    }
failed3(z_6: Fault):
    end fault(z_6)
ok4():
    ask engine.call.Node2D.set_rotation(t_4, delta_2) @_process#func_3 {
        ok() -> ok1()
    }
bad5():
    ask rt.fail.BindingTerminated(_process#func_1) @_process#func_1 {
        failed(y_8) -> failed6(y_8)
    }
failed6(z_9: Fault):
    end fault(z_9)
ok7():
    old_3: Empty+float = swap member.script.Drift.last(self_1, Full(delta_2))
    t_4: Node2D = pure view(self_1)
    ok_7: bool = check @rt.object_alive(t_4)
    case ok_7 {
        false() -> bad2()
        true() -> ok4()
    }
}

script.Drift.extends._process(Ctx, script.Drift, float) -> () {
start0(ctx_0: Ctx, self_1: script.Drift, delta_2: float):
    ok_7: bool = check depthOk(@rt.depth())
    case ok_7 {
        false() -> bad3()
        true() -> ok5()
    }
ok1():
    end ok()
fault2(z_4: Fault):
    end fault(z_4)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_5) -> failed4(y_5)
    }
failed4(z_6: Fault):
    end fault(z_6)
ok5():
    call script.Drift._process(ctx_0, self_1, delta_2) @ℓ {
        ok() -> ok1()
        fault(y_3) -> fault2(y_3)
    }
}

script.Drift.turn(Ctx, script.Drift, float) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift, radians_2: float):
    t_3: Node2D = pure view(self_1)
    ok_12: bool = check @rt.object_alive(t_3)
    case ok_12 {
        false() -> bad6()
        true() -> ok8()
    }
ok1():
    t_4: Node2D = pure view(self_1)
    ok_9: bool = check @rt.object_alive(t_4)
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok2(z_6: float):
    end ok(z_6)
bad3():
    ask rt.fail.ObjectFreed(turn#func_4) @turn#func_4 {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    ask engine.call.Node2D.get_rotation(t_4) @turn#func_4 {
        ok(y_5) -> ok2(y_5)
    }
bad6():
    ask rt.fail.ObjectFreed(turn#func_2) @turn#func_2 {
        failed(y_10) -> failed7(y_10)
    }
failed7(z_11: Fault):
    end fault(z_11)
ok8():
    ask engine.call.Node2D.set_rotation(t_3, radians_2) @turn#func_2 {
        ok() -> ok1()
    }
}

script.Drift.extends.turn(Ctx, script.Drift, float) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift, radians_2: float):
    ok_9: bool = check depthOk(@rt.depth())
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_4: float):
    end ok(z_4)
fault2(z_6: Fault):
    end fault(z_6)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.Drift.turn(ctx_0, self_1, radians_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Drift.wait(Ctx, script.Drift, Timer, float) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift, timer_2: Timer, sec_3: float):
    ok_11: bool = check @rt.object_alive(timer_2)
    case ok_11 {
        false() -> bad6()
        true() -> ok8()
    }
ok1():
    ok_8: bool = check @rt.object_alive(timer_2)
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok2(z_5: float):
    end ok(z_5)
bad3():
    ask rt.fail.ObjectFreed(wait#func_2) @wait#func_2 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    ask engine.call.Timer.get_wait_time(timer_2) @wait#func_2 {
        ok(y_4) -> ok2(y_4)
    }
bad6():
    ask rt.fail.ObjectFreed(wait#func_1) @wait#func_1 {
        failed(y_9) -> failed7(y_9)
    }
failed7(z_10: Fault):
    end fault(z_10)
ok8():
    ask engine.call.Timer.set_wait_time(timer_2, sec_3) @wait#func_1 {
        ok() -> ok1()
    }
}

script.Drift.extends.wait(Ctx, script.Drift, Timer, float) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift, timer_2: Timer, sec_3: float):
    ok_10: bool = check depthOk(@rt.depth())
    case ok_10 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_5: float):
    end ok(z_5)
fault2(z_7: Fault):
    end fault(z_7)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_8) -> failed4(y_8)
    }
failed4(z_9: Fault):
    end fault(z_9)
ok5():
    call script.Drift.wait(ctx_0, self_1, timer_2, sec_3) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_6) -> fault2(y_6)
    }
}

script.Drift.one_shot(Ctx, script.Drift, Timer, bool) -> (bool) {
start0(ctx_0: Ctx, self_1: script.Drift, timer_2: Timer, on_3: bool):
    ok_11: bool = check @rt.object_alive(timer_2)
    case ok_11 {
        false() -> bad6()
        true() -> ok8()
    }
ok1():
    ok_8: bool = check @rt.object_alive(timer_2)
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok2(z_5: bool):
    end ok(z_5)
bad3():
    ask rt.fail.ObjectFreed(one_shot#func_2) @one_shot#func_2 {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    ask engine.call.Timer.is_one_shot(timer_2) @one_shot#func_2 {
        ok(y_4) -> ok2(y_4)
    }
bad6():
    ask rt.fail.ObjectFreed(one_shot#func_1) @one_shot#func_1 {
        failed(y_9) -> failed7(y_9)
    }
failed7(z_10: Fault):
    end fault(z_10)
ok8():
    ask engine.call.Timer.set_one_shot(timer_2, on_3) @one_shot#func_1 {
        ok() -> ok1()
    }
}

script.Drift.extends.one_shot(Ctx, script.Drift, Timer, bool) -> (bool) {
start0(ctx_0: Ctx, self_1: script.Drift, timer_2: Timer, on_3: bool):
    ok_10: bool = check depthOk(@rt.depth())
    case ok_10 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_5: bool):
    end ok(z_5)
fault2(z_7: Fault):
    end fault(z_7)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_8) -> failed4(y_8)
    }
failed4(z_9: Fault):
    end fault(z_9)
ok5():
    call script.Drift.one_shot(ctx_0, self_1, timer_2, on_3) @ℓ {
        ok(y_4) -> ok1(y_4)
        fault(y_6) -> fault2(y_6)
    }
}

script.Drift.same(Ctx, script.Drift, float) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift, x_2: float):
    end ok(x_2)
}

script.Drift.extends.same(Ctx, script.Drift, float) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift, x_2: float):
    ok_9: bool = check depthOk(@rt.depth())
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_4: float):
    end ok(z_4)
fault2(z_6: Fault):
    end fault(z_6)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.Drift.same(ctx_0, self_1, x_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}

script.Drift.pace(Ctx, script.Drift) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift):
    ok_9: bool = check @rt.binding_live.script.Drift(self_1)
    case ok_9 {
        false() -> bad4()
        true() -> ok6()
    }
got1(z_3: float):
    end ok(z_3)
bad2():
    ask rt.fail.SlotEmpty(pace#func_1) @pace#func_1 {
        failed(y_4) -> failed3(y_4)
    }
failed3(z_5: Fault):
    end fault(z_5)
bad4():
    ask rt.fail.BindingTerminated(pace#func_1) @pace#func_1 {
        failed(y_7) -> failed5(y_7)
    }
failed5(z_8: Fault):
    end fault(z_8)
ok6():
    t_2: Empty+float = load member.script.Drift.speed(self_1)
    case t_2 {
        Empty() -> bad2()
        Full(o_6) -> got1(o_6)
    }
}

script.Drift.extends.pace(Ctx, script.Drift) -> (float) {
start0(ctx_0: Ctx, self_1: script.Drift):
    ok_8: bool = check depthOk(@rt.depth())
    case ok_8 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_3: float):
    end ok(z_3)
fault2(z_5: Fault):
    end fault(z_5)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
ok5():
    call script.Drift.pace(ctx_0, self_1) @ℓ {
        ok(y_2) -> ok1(y_2)
        fault(y_4) -> fault2(y_4)
    }
}

script.Drift.place(Ctx, script.Drift, Vector2) -> (Vector2) {
start0(ctx_0: Ctx, self_1: script.Drift, to_2: Vector2):
    ok_16: bool = check @rt.binding_live.script.Drift(self_1)
    case ok_16 {
        false() -> bad9()
        true() -> ok11()
    }
ok1():
    t_5: Node2D = pure view(self_1)
    ok_10: bool = check @rt.object_alive(t_5)
    case ok_10 {
        false() -> bad3()
        true() -> ok5()
    }
ok2(z_7: Vector2):
    end ok(z_7)
bad3():
    ask rt.fail.ObjectFreed(place#func_5) @place#func_5 {
        failed(y_8) -> failed4(y_8)
    }
failed4(z_9: Fault):
    end fault(z_9)
ok5():
    ask engine.call.Node2D.get_position(t_5) @place#func_5 {
        ok(y_6) -> ok2(y_6)
    }
bad6():
    ask rt.fail.ObjectFreed(place#func_3) @place#func_3 {
        failed(y_11) -> failed7(y_11)
    }
failed7(z_12: Fault):
    end fault(z_12)
ok8():
    ask engine.call.Node2D.set_position(t_4, to_2) @place#func_3 {
        ok() -> ok1()
    }
bad9():
    ask rt.fail.BindingTerminated(place#func_1) @place#func_1 {
        failed(y_14) -> failed10(y_14)
    }
failed10(z_15: Fault):
    end fault(z_15)
ok11():
    old_3: Empty+Vector2 = swap member.script.Drift.home(self_1, Full(to_2))
    t_4: Node2D = pure view(self_1)
    ok_13: bool = check @rt.object_alive(t_4)
    case ok_13 {
        false() -> bad6()
        true() -> ok8()
    }
}

script.Drift.extends.place(Ctx, script.Drift, Vector2) -> (Vector2) {
start0(ctx_0: Ctx, self_1: script.Drift, to_2: Vector2):
    ok_9: bool = check depthOk(@rt.depth())
    case ok_9 {
        false() -> bad3()
        true() -> ok5()
    }
ok1(z_4: Vector2):
    end ok(z_4)
fault2(z_6: Fault):
    end fault(z_6)
bad3():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
ok5():
    call script.Drift.place(ctx_0, self_1, to_2) @ℓ {
        ok(y_3) -> ok1(y_3)
        fault(y_5) -> fault2(y_5)
    }
}
