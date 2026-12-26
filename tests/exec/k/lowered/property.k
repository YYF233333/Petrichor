type Task[R] = class
type Object = class
type RefCounted = class extends Object
type Node = class extends Object
type Points = class extends RefCounted
type script.Path = interface
type script.Plain = class extends Node bound implements [script.Path]
type script.Line = class extends Node bound implements [script.Path]
storage member.script.Plain.points(script.Plain): Points shared pre @rt.binding_live.script.Plain(#0) else BindingTerminated empty SlotEmpty
storage static.script.A.made(): int shared empty SlotEmpty
storage rt.binding_live.script.Path(script.Path): bool ro shared empty BindingTerminated
storage rt.binding_live.script.Plain(script.Plain): bool ro shared empty BindingTerminated
storage rt.shares.script.Path.self.points.get(script.Path): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
request test.push(Points, int) borrow [0] { done(bool) }
request test.line_points(script.Line) yields { done(Points) }
request test.set_line_points(script.Line, Points) borrow [1] yields { done() }
request value.copy[Points](Points) borrow [0] { done(Points) }
request value.drop[Points](Points) take [0] releases { done() }
request value.drop[script.Path](script.Path) take [0] yields releases { done() }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Path.self.points.get(Ctx, Unowned[script.Path]) -> (Points) ctx sync slot delta 1 pre @rt.binding_live.script.Path(#1) else BindingTerminated { ok fault }
contract script.Path.self.points.set(Ctx, Unowned[script.Path], Points) -> () ctx sync slot delta 1 pre @rt.binding_live.script.Path(#1) else BindingTerminated { ok fault }
contract script.Plain.var.points.get(Ctx, script.Plain) -> (Points) ctx sync delta 1 { ok fault }
contract script.Plain.var.points.set(Ctx, script.Plain, Points) -> () ctx sync delta 1 { ok fault }
contract script.Line.var.points.get(Ctx, script.Line) -> (Points) ctx sync delta 1 { ok fault }
contract script.Line.var.points.set(Ctx, script.Line, Points) -> () ctx sync delta 1 { ok fault }
contract script.A.func.next(Ctx) -> (int) ctx sync delta 1 { ok fault }
contract script.A.func.add(Ctx, script.Path) -> () ctx sync delta 1 { ok fault }
impl script.Plain: script.Path.self.points.get = script.Plain.var.points.get
impl script.Plain: script.Path.self.points.set = script.Plain.var.points.set
impl script.Line: script.Path.self.points.get = script.Line.var.points.get
impl script.Line: script.Path.self.points.set = script.Line.var.points.set
block script.Plain.var.points.get got1 uses [ctx_0, self_1] borrows [z_3 slot]
block script.Plain.var.points.get done2 uses [ctx_0, self_1]
block script.Plain.var.points.get bad3 uses [ctx_0, self_1]
block script.Plain.var.points.get bad5 uses [ctx_0, self_1]
block script.Plain.var.points.get ok7 uses [ctx_0, self_1] facts [@rt.binding_live.script.Plain(self_1)]
block script.Plain.var.points.set rel1 uses [ctx_0, self_1]
block script.Plain.var.points.set rel2 uses [ctx_0, self_1]
block script.Plain.var.points.set bad3 uses [ctx_0, self_1, new_2]
block script.Plain.var.points.set failed4 uses [new_2]
block script.Plain.var.points.set rel5 uses [z_7]
block script.Plain.var.points.set ok6 uses [ctx_0, self_1, new_2] facts [@rt.binding_live.script.Plain(self_1)]
block script.Line.var.points.get done1 uses [ctx_0, self_1]
block script.Line.var.points.set done1 uses [ctx_0, self_1, new_2]
block script.A.func.next got1 uses [ctx_0]
block script.A.func.next got2 uses [ctx_0]
block script.A.func.next bad3 uses [ctx_0]
block script.A.func.next bad5 uses [ctx_0]
block script.A.func.add out1 uses [ctx_0, x_1]
block script.A.func.add got2 uses [ctx_0, x_1]
block script.A.func.add true3 uses [ctx_0, x_1]
block script.A.func.add ok4 uses [ctx_0, x_1]
block script.A.func.add fault5 uses [x_1]
block script.A.func.add rel6 uses [z_9]
block script.A.func.add bad7 uses [ctx_0, x_1, t_4]
block script.A.func.add failed8 uses [x_1]
block script.A.func.add rel9 uses [z_11]
block script.A.func.add bad10 uses [ctx_0, x_1, t_4]
block script.A.func.add failed11 uses [x_1]
block script.A.func.add rel12 uses [z_13]
block script.A.func.add ok13 uses [ctx_0, x_1, t_4] facts [@rt.binding_live.script.Path(t_4)]
block script.A.func.add ok14 uses [ctx_0, x_1, t_4] facts [@rt.binding_live.script.Path(t_4), depthOk(@rt.depth())]
block script.A.func.add false15 uses [ctx_0, x_1]
block script.A.func.add bad16 uses [ctx_0, x_1]
block script.A.func.add failed17 uses [x_1]
block script.A.func.add rel18 uses [z_18]
block script.A.func.add ok19 uses [ctx_0, x_1, r_20]
block script.A.func.add out20 uses [ctx_0, x_1, r_20, z_22]
block script.A.func.add Full21 uses [ctx_0, x_1, r_20, z_22] borrows [z_24 of r_20]
block script.A.func.add done22 uses [ctx_0, x_1, r_20, z_22, z_24]
block script.A.func.add Empty23 uses [ctx_0, x_1, r_20, z_22]
block script.A.func.add ok24 uses [ctx_0, x_1, r_20, z_22]
block script.A.func.add done25 uses [ctx_0, x_1, r_20, z_22, z_30]
block script.A.func.add ok26 uses [ctx_0, x_1, r_20, z_22]
block script.A.func.add fault27 uses [x_1, r_20]
block script.A.func.add rel28 uses [x_1, z_35]
block script.A.func.add rel29 uses [z_35]
block script.A.func.add rel30 uses [x_1, z_35]
block script.A.func.add bad31 uses [ctx_0, x_1, r_20, z_22, z_30, t_33]
block script.A.func.add failed32 uses [x_1, r_20, z_30]
block script.A.func.add rel33 uses [x_1, r_20, z_39]
block script.A.func.add rel34 uses [x_1, z_39]
block script.A.func.add rel35 uses [z_39]
block script.A.func.add rel36 uses [x_1, z_39]
block script.A.func.add bad37 uses [ctx_0, x_1, r_20, z_22, z_30, t_33]
block script.A.func.add failed38 uses [x_1, r_20, z_30]
block script.A.func.add rel39 uses [x_1, r_20, z_43]
block script.A.func.add rel40 uses [x_1, z_43]
block script.A.func.add rel41 uses [z_43]
block script.A.func.add rel42 uses [x_1, z_43]
block script.A.func.add ok43 uses [ctx_0, x_1, r_20, z_22, z_30, t_33] facts [@rt.binding_live.script.Path(t_33)]
block script.A.func.add ok44 uses [ctx_0, x_1, r_20, z_22, z_30, t_33] facts [@rt.binding_live.script.Path(t_33), depthOk(@rt.depth())]
block script.A.func.add fault45 uses [x_1, r_20]
block script.A.func.add rel46 uses [x_1, z_49]
block script.A.func.add rel47 uses [z_49]
block script.A.func.add rel48 uses [x_1, z_49]
block script.A.func.add bad49 uses [ctx_0, x_1, r_20, z_22, t_28]
block script.A.func.add failed50 uses [x_1, r_20]
block script.A.func.add rel51 uses [x_1, z_53]
block script.A.func.add rel52 uses [z_53]
block script.A.func.add rel53 uses [x_1, z_53]
block script.A.func.add bad54 uses [ctx_0, x_1, r_20, z_22, t_28]
block script.A.func.add failed55 uses [x_1, r_20]
block script.A.func.add rel56 uses [x_1, z_57]
block script.A.func.add rel57 uses [z_57]
block script.A.func.add rel58 uses [x_1, z_57]
block script.A.func.add ok59 uses [ctx_0, x_1, r_20, z_22, t_28] facts [@rt.binding_live.script.Path(t_28)]
block script.A.func.add ok60 uses [ctx_0, x_1, r_20, z_22, t_28] facts [@rt.binding_live.script.Path(t_28), depthOk(@rt.depth())]
block script.A.func.add rel61 uses [ctx_0, x_1, z_22]
block script.A.func.add rel63 uses [ctx_0, x_1, z_22]
block script.A.func.add fault64 uses [x_1, r_20]
block script.A.func.add rel65 uses [x_1, z_65]
block script.A.func.add rel66 uses [z_65]
block script.A.func.add rel67 uses [x_1, z_65]
block script.A.func.add bad68 uses [ctx_0, x_1, r_20]
block script.A.func.add failed69 uses [x_1, r_20]
block script.A.func.add rel70 uses [x_1, z_69]
block script.A.func.add rel71 uses [z_69]
block script.A.func.add rel72 uses [x_1, z_69]
block script.A.func.add ok73 uses [ctx_0, x_1, r_20] facts [depthOk(@rt.depth())]

script.Plain.var.points.get(Ctx, script.Plain) -> (Points) {
start0(ctx_0: Ctx, self_1: script.Plain):
    ok_11: bool = check @rt.binding_live.script.Plain(self_1)
    case ok_11 {
        false() -> bad5()
        true() -> ok7()
    }
got1(z_3: &Points):
    ask value.copy[Points](z_3) @ℓ {
        done(y_4) -> done2(y_4)
    }
done2(z_5: Points):
    end ok(z_5)
bad3():
    ask rt.fail.SlotEmpty(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    end fault(z_7)
bad5():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_9) -> failed6(y_9)
    }
failed6(z_10: Fault):
    end fault(z_10)
ok7():
    t_2: Empty+&Points = load member.script.Plain.points(self_1)
    case t_2 {
        Empty() -> bad3()
        Full(o_8) -> got1(o_8)
    }
}

script.Plain.var.points.set(Ctx, script.Plain, Points) -> () {
start0(ctx_0: Ctx, self_1: script.Plain, new_2: Points):
    ok_8: bool = check @rt.binding_live.script.Plain(self_1)
    case ok_8 {
        false() -> bad3()
        true() -> ok6()
    }
rel1():
    end ok()
rel2(o_4: Points):
    ask value.drop[Points](o_4) @ℓ {
        done() -> rel1()
    }
bad3():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_6) -> failed4(y_6)
    }
failed4(z_7: Fault):
    ask value.drop[Points](new_2) @ℓ {
        done() -> rel5()
    }
rel5():
    end fault(z_7)
ok6():
    old_3: Empty+Points = swap member.script.Plain.points(self_1, Full(new_2))
    case old_3 {
        Empty() -> rel1()
        Full(o_5) -> rel2(o_5)
    }
}

script.Line.var.points.get(Ctx, script.Line) -> (Points) {
start0(ctx_0: Ctx, self_1: script.Line):
    ask test.line_points(self_1) @ℓ {
        done(y_2) -> done1(y_2)
    }
done1(z_3: Points):
    end ok(z_3)
}

script.Line.var.points.set(Ctx, script.Line, Points) -> () {
start0(ctx_0: Ctx, self_1: script.Line, new_2: Points):
    ask test.set_line_points(self_1, new_2) @ℓ {
        done() -> done1()
    }
done1():
    ask value.drop[Points](new_2) @ℓ {
        done() -> rel2()
    }
rel2():
    end ok()
}

script.A.func.next(Ctx) -> (int) {
start0(ctx_0: Ctx):
    t_1: Empty+int = load static.script.A.made()
    case t_1 {
        Empty() -> bad5()
        Full(o_12) -> got1(o_12)
    }
got1(z_2: int):
    t_3: int = pure addInt(z_2, 1)
    old_4: Empty+int = swap static.script.A.made(Full(t_3))
    t_5: Empty+int = load static.script.A.made()
    case t_5 {
        Empty() -> bad3()
        Full(o_9) -> got2(o_9)
    }
got2(z_6: int):
    end ok(z_6)
bad3():
    ask rt.fail.SlotEmpty(ℓ) @ℓ {
        failed(y_7) -> failed4(y_7)
    }
failed4(z_8: Fault):
    end fault(z_8)
bad5():
    ask rt.fail.SlotEmpty(ℓ) @ℓ {
        failed(y_10) -> failed6(y_10)
    }
failed6(z_11: Fault):
    end fault(z_11)
}

script.A.func.add(Ctx, script.Path) -> () {
start0(ctx_0: Ctx, x_1: script.Path):
    t_2: Empty+bool = load rt.shares.script.Path.self.points.get(x_1)
    case t_2 {
        Empty() -> bad16()
        Full(o_19) -> got2(o_19)
    }
out1(r_20: Empty+Points):
    ok_72: bool = check depthOk(@rt.depth())
    case ok_72 {
        false() -> bad68()
        true() -> ok73()
    }
got2(z_3: bool):
    case z_3 {
        true() -> true3()
        false() -> false15()
    }
true3():
    t_4: Unowned[script.Path] = pure view(x_1)
    ok_15: bool = check @rt.binding_live.script.Path(t_4)
    case ok_15 {
        false() -> bad7()
        true() -> ok13()
    }
ok4(z_6: Points):
    t_7: Empty+Points = pure Full(z_6)
    jump out1(t_7)
fault5(z_9: Fault):
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel6()
    }
rel6():
    end fault(z_9)
bad7():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_10) -> failed8(y_10)
    }
failed8(z_11: Fault):
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel9()
    }
rel9():
    end fault(z_11)
bad10():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_12) -> failed11(y_12)
    }
failed11(z_13: Fault):
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel12()
    }
rel12():
    end fault(z_13)
ok13():
    ok_14: bool = check depthOk(@rt.depth())
    case ok_14 {
        false() -> bad10()
        true() -> ok14()
    }
ok14():
    call dispatch script.Path.self.points.get(ctx_0, t_4) @ℓ {
        ok(y_5) -> ok4(y_5)
        fault(y_8) -> fault5(y_8)
    }
false15():
    t_16: Empty+Points = pure Empty()
    jump out1(t_16)
bad16():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_17) -> failed17(y_17)
    }
failed17(z_18: Fault):
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel18()
    }
rel18():
    end fault(z_18)
ok19(z_22: int):
    b_23: &Empty+Points = pure borrow(r_20)
    case b_23 {
        Full(c_27) -> Full21(c_27)
        Empty() -> Empty23()
    }
out20():
    case r_20 {
        Empty() -> rel61()
        Full(o_63) -> rel63(o_63)
    }
Full21(z_24: &Points):
    ask test.push(z_24, z_22) @ℓ {
        done(y_25) -> done22(y_25)
    }
done22(z_26: bool):
    jump out20()
Empty23():
    t_28: Unowned[script.Path] = pure view(x_1)
    ok_61: bool = check @rt.binding_live.script.Path(t_28)
    case ok_61 {
        false() -> bad49()
        true() -> ok59()
    }
ok24(z_30: Points):
    ask test.push(z_30, z_22) @ℓ {
        done(y_31) -> done25(y_31)
    }
done25(z_32: bool):
    t_33: Unowned[script.Path] = pure view(x_1)
    ok_47: bool = check @rt.binding_live.script.Path(t_33)
    case ok_47 {
        false() -> bad31()
        true() -> ok43()
    }
ok26():
    jump out20()
fault27(z_35: Fault):
    case r_20 {
        Empty() -> rel28()
        Full(o_37) -> rel30(o_37)
    }
rel28():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel29()
    }
rel29():
    end fault(z_35)
rel30(o_36: Points):
    ask value.drop[Points](o_36) @ℓ {
        done() -> rel28()
    }
bad31():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_38) -> failed32(y_38)
    }
failed32(z_39: Fault):
    ask value.drop[Points](z_30) @ℓ {
        done() -> rel33()
    }
rel33():
    case r_20 {
        Empty() -> rel34()
        Full(o_41) -> rel36(o_41)
    }
rel34():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel35()
    }
rel35():
    end fault(z_39)
rel36(o_40: Points):
    ask value.drop[Points](o_40) @ℓ {
        done() -> rel34()
    }
bad37():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_42) -> failed38(y_42)
    }
failed38(z_43: Fault):
    ask value.drop[Points](z_30) @ℓ {
        done() -> rel39()
    }
rel39():
    case r_20 {
        Empty() -> rel40()
        Full(o_45) -> rel42(o_45)
    }
rel40():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel41()
    }
rel41():
    end fault(z_43)
rel42(o_44: Points):
    ask value.drop[Points](o_44) @ℓ {
        done() -> rel40()
    }
ok43():
    ok_46: bool = check depthOk(@rt.depth())
    case ok_46 {
        false() -> bad37()
        true() -> ok44()
    }
ok44():
    call dispatch script.Path.self.points.set(ctx_0, t_33, z_30) @ℓ {
        ok() -> ok26()
        fault(y_34) -> fault27(y_34)
    }
fault45(z_49: Fault):
    case r_20 {
        Empty() -> rel46()
        Full(o_51) -> rel48(o_51)
    }
rel46():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel47()
    }
rel47():
    end fault(z_49)
rel48(o_50: Points):
    ask value.drop[Points](o_50) @ℓ {
        done() -> rel46()
    }
bad49():
    ask rt.fail.BindingTerminated(ℓ) @ℓ {
        failed(y_52) -> failed50(y_52)
    }
failed50(z_53: Fault):
    case r_20 {
        Empty() -> rel51()
        Full(o_55) -> rel53(o_55)
    }
rel51():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel52()
    }
rel52():
    end fault(z_53)
rel53(o_54: Points):
    ask value.drop[Points](o_54) @ℓ {
        done() -> rel51()
    }
bad54():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_56) -> failed55(y_56)
    }
failed55(z_57: Fault):
    case r_20 {
        Empty() -> rel56()
        Full(o_59) -> rel58(o_59)
    }
rel56():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel57()
    }
rel57():
    end fault(z_57)
rel58(o_58: Points):
    ask value.drop[Points](o_58) @ℓ {
        done() -> rel56()
    }
ok59():
    ok_60: bool = check depthOk(@rt.depth())
    case ok_60 {
        false() -> bad54()
        true() -> ok60()
    }
ok60():
    call dispatch script.Path.self.points.get(ctx_0, t_28) @ℓ {
        ok(y_29) -> ok24(y_29)
        fault(y_48) -> fault45(y_48)
    }
rel61():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel62()
    }
rel62():
    end ok()
rel63(o_62: Points):
    ask value.drop[Points](o_62) @ℓ {
        done() -> rel61()
    }
fault64(z_65: Fault):
    case r_20 {
        Empty() -> rel65()
        Full(o_67) -> rel67(o_67)
    }
rel65():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel66()
    }
rel66():
    end fault(z_65)
rel67(o_66: Points):
    ask value.drop[Points](o_66) @ℓ {
        done() -> rel65()
    }
bad68():
    ask rt.fail.CallDepth(ℓ) @ℓ {
        failed(y_68) -> failed69(y_68)
    }
failed69(z_69: Fault):
    case r_20 {
        Empty() -> rel70()
        Full(o_71) -> rel72(o_71)
    }
rel70():
    ask value.drop[script.Path](x_1) @ℓ {
        done() -> rel71()
    }
rel71():
    end fault(z_69)
rel72(o_70: Points):
    ask value.drop[Points](o_70) @ℓ {
        done() -> rel70()
    }
ok73():
    call script.A.func.next(ctx_0) @ℓ {
        ok(y_21) -> ok19(y_21)
        fault(y_64) -> fault64(y_64)
    }
}
