type Object = class
type MainLoop = class extends Object
type Node = class extends Object
type SceneTree = class extends MainLoop
type script.Tasks = class extends Node bound
type Task[R] = class
storage rt.object_alive(Object): bool ro shared
storage rt.task_plan(Task): Reason ro shared
request rt.fail.ObjectFreed(Site) fails ObjectFreed { failed(Fault) fault }
request rt.fail.SignalSourceGone(Site) fails SignalSourceGone { failed(Fault) fault }
request task.start.script.Tasks.first_node(Ctx, script.Tasks) borrow [1] yields { started(Task[Node]) failed(Fault) fault }
request task.start.script.Tasks.wait_frames(Ctx, script.Tasks) borrow [1] yields { started(Task[()]) failed(Fault) fault }
request task.detach(Task, script.Tasks) borrow [0, 1] { done() failed(Fault) fault }
request task.release(Task) take [0] yields releases { done() }
request value.drop[Object](Object) take [0] yields releases { done() }
request task.wait_signal.SceneTree.node_added(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[Node]) failed(Fault) fault }
request task.wait_signal.SceneTree.process_frame(Object) borrow [0] yields pre @rt.object_alive(#0) else SignalSourceGone { waiting(Ticket[()]) failed(Fault) fault }
request engine.call.Node.get_tree(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(SceneTree) null(Fault) fault }
contract script.Tasks.class.attach(Ctx, script.Tasks) -> () ctx sync final { ok fault }
contract script.Tasks.wait_frames(Ctx, script.Tasks) -> () ctx run final { ok fault stop }
contract script.Tasks.first_node(Ctx, script.Tasks) -> (Node) ctx run final { ok fault stop }
contract script.Tasks.start(Ctx, script.Tasks) -> () delta 1 { ok fault stop }
block script.Tasks.wait_frames ok1 uses [ctx_0, self_1]
block script.Tasks.wait_frames halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames waiting3 uses [ctx_0, self_1, t_6]
block script.Tasks.wait_frames halt4 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames woke5 uses [ctx_0, self_1, t_6]
block script.Tasks.wait_frames halt6 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames rel7 uses [ctx_0, self_1, z_10]
block script.Tasks.wait_frames ok8 uses [ctx_0, self_1]
block script.Tasks.wait_frames halt9 uses [ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames waiting10 uses [ctx_0, self_1, z_14, t_16]
block script.Tasks.wait_frames halt11 uses [t_16, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames woke12 uses [ctx_0, self_1, z_14, t_16]
block script.Tasks.wait_frames halt13 uses [t_16, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames rel14 uses [ctx_0, self_1, z_14]
block script.Tasks.wait_frames halt15 uses [ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames go16 uses [ctx_0, self_1, z_14]
block script.Tasks.wait_frames chk17 uses [ctx_0, self_1, z_14] facts [isRun(ctx_0)]
block script.Tasks.wait_frames go18 uses [ctx_0, self_1, z_14, t_16, z_20]
block script.Tasks.wait_frames chk19 uses [ctx_0, self_1, z_14, t_16, z_20] facts [isRun(ctx_0)]
block script.Tasks.wait_frames stopped20 uses [t_16]
block script.Tasks.wait_frames halt21 uses [t_16, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames go22 uses [ctx_0, self_1, z_14, t_16, z_18]
block script.Tasks.wait_frames chk23 uses [ctx_0, self_1, z_14, t_16, z_18] facts [isRun(ctx_0)]
block script.Tasks.wait_frames go24 uses [ctx_0, self_1, z_14, t_16, z_18]
block script.Tasks.wait_frames chk25 uses [ctx_0, self_1, z_14, t_16, z_18] facts [isRun(ctx_0)]
block script.Tasks.wait_frames failed26 uses [t_16]
block script.Tasks.wait_frames bad27 uses [ctx_0, self_1, z_14, t_16]
block script.Tasks.wait_frames failed28 uses [t_16]
block script.Tasks.wait_frames ok29 uses [ctx_0, self_1, z_14, t_16] facts [@rt.object_alive(t_16)]
block script.Tasks.wait_frames go30 uses [ctx_0, self_1, z_14]
block script.Tasks.wait_frames chk31 uses [ctx_0, self_1, z_14] facts [isRun(ctx_0)]
block script.Tasks.wait_frames bad33 uses [ctx_0, self_1, t_12]
block script.Tasks.wait_frames ok35 uses [ctx_0, self_1, t_12] facts [@rt.object_alive(t_12)]
block script.Tasks.wait_frames go36 uses [ctx_0, self_1, t_6, z_10]
block script.Tasks.wait_frames chk37 uses [ctx_0, self_1, t_6, z_10] facts [isRun(ctx_0)]
block script.Tasks.wait_frames stopped38 uses [t_6]
block script.Tasks.wait_frames halt39 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.wait_frames go40 uses [ctx_0, self_1, t_6, z_8]
block script.Tasks.wait_frames chk41 uses [ctx_0, self_1, t_6, z_8] facts [isRun(ctx_0)]
block script.Tasks.wait_frames go42 uses [ctx_0, self_1, t_6, z_8]
block script.Tasks.wait_frames chk43 uses [ctx_0, self_1, t_6, z_8] facts [isRun(ctx_0)]
block script.Tasks.wait_frames failed44 uses [t_6]
block script.Tasks.wait_frames bad45 uses [ctx_0, self_1, t_6]
block script.Tasks.wait_frames failed46 uses [t_6]
block script.Tasks.wait_frames ok47 uses [ctx_0, self_1, t_6] facts [@rt.object_alive(t_6)]
block script.Tasks.wait_frames go48 uses [ctx_0, self_1, z_4]
block script.Tasks.wait_frames chk49 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Tasks.wait_frames bad51 uses [ctx_0, self_1, t_2]
block script.Tasks.wait_frames ok53 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Tasks.first_node ok1 uses [ctx_0, self_1]
block script.Tasks.first_node halt2 uses [ctx_0] facts [isRun(ctx_0)]
block script.Tasks.first_node waiting3 uses [ctx_0, self_1, t_6]
block script.Tasks.first_node halt4 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.first_node woke5 uses [ctx_0, self_1, t_6]
block script.Tasks.first_node halt6 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.first_node rel7 uses [ctx_0, self_1, z_10]
block script.Tasks.first_node halt8 uses [ctx_0] facts [isRun(ctx_0)]
block script.Tasks.first_node go9 uses [ctx_0, self_1, z_10]
block script.Tasks.first_node chk10 uses [ctx_0, self_1, z_10] facts [isRun(ctx_0)]
block script.Tasks.first_node go11 uses [ctx_0, self_1, t_6, z_10]
block script.Tasks.first_node chk12 uses [ctx_0, self_1, t_6, z_10] facts [isRun(ctx_0)]
block script.Tasks.first_node stopped13 uses [t_6]
block script.Tasks.first_node halt14 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.first_node go15 uses [ctx_0, self_1, t_6, z_8]
block script.Tasks.first_node chk16 uses [ctx_0, self_1, t_6, z_8] facts [isRun(ctx_0)]
block script.Tasks.first_node go17 uses [ctx_0, self_1, t_6, z_8]
block script.Tasks.first_node chk18 uses [ctx_0, self_1, t_6, z_8] facts [isRun(ctx_0)]
block script.Tasks.first_node failed19 uses [t_6]
block script.Tasks.first_node bad20 uses [ctx_0, self_1, t_6]
block script.Tasks.first_node failed21 uses [t_6]
block script.Tasks.first_node ok22 uses [ctx_0, self_1, t_6] facts [@rt.object_alive(t_6)]
block script.Tasks.first_node go23 uses [ctx_0, self_1, z_4]
block script.Tasks.first_node chk24 uses [ctx_0, self_1, z_4] facts [isRun(ctx_0)]
block script.Tasks.first_node bad26 uses [ctx_0, self_1, t_2]
block script.Tasks.first_node ok28 uses [ctx_0, self_1, t_2] facts [@rt.object_alive(t_2)]
block script.Tasks.start started1 uses [ctx_0, self_1]
block script.Tasks.start halt2 uses [z_3, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start rel3 uses [z_4, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start done4 uses [ctx_0, self_1, t_6]
block script.Tasks.start halt5 uses [t_6, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start rel6 uses [z_7, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start rel7 uses [ctx_0, self_1]
block script.Tasks.start started8 uses [ctx_0, self_1]
block script.Tasks.start halt9 uses [z_9, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start rel10 uses [z_10, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start done11 uses [ctx_0, self_1, t_12]
block script.Tasks.start halt12 uses [t_12, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start rel13 uses [z_13, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start halt14 uses [t_12, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start rel15 uses [z_14, ctx_0] facts [isRun(ctx_0)]
block script.Tasks.start go17 uses [ctx_0, self_1, t_12]
block script.Tasks.start chk18 uses [ctx_0, self_1, t_12] facts [isRun(ctx_0)]
block script.Tasks.start go19 uses [ctx_0, self_1, t_12]
block script.Tasks.start chk20 uses [ctx_0, self_1, t_12] facts [isRun(ctx_0)]
block script.Tasks.start failed21 uses [t_12]
block script.Tasks.start rel22 uses [z_26]
block script.Tasks.start go23 uses [ctx_0, self_1, z_9]
block script.Tasks.start chk24 uses [ctx_0, self_1, z_9] facts [isRun(ctx_0)]
block script.Tasks.start go26 uses [ctx_0, self_1, t_6]
block script.Tasks.start chk27 uses [ctx_0, self_1, t_6] facts [isRun(ctx_0)]
block script.Tasks.start failed28 uses [t_6]
block script.Tasks.start rel29 uses [z_40]
block script.Tasks.start go30 uses [ctx_0, self_1, z_3]
block script.Tasks.start chk31 uses [ctx_0, self_1, z_3] facts [isRun(ctx_0)]

script.Tasks.class.attach(Ctx, script.Tasks) -> () {
start0(ctx_0: Ctx, self_1: script.Tasks):
    end ok()
}

script.Tasks.wait_frames(Ctx, script.Tasks) -> () {
start0(ctx_0: Ctx, self_1: script.Tasks):
    t_2: Node = pure view(self_1)
    ok_95: bool = check @rt.object_alive(t_2)
    case ok_95 {
        false() -> bad51()
        true() -> ok53()
    }
ok1(z_4: SceneTree):
    case ctx_0 {
        sync(i_89) -> go48()
        run(t_90) -> chk49(t_90)
    }
halt2(z_5: Reason):
    end stop(z_5)
waiting3(z_8: Ticket[()]):
    case ctx_0 {
        sync(i_79) -> go42()
        run(t_80) -> chk43(t_80)
    }
halt4(z_9: Reason):
    end stop(z_9) hand(t_6)
woke5(z_10: ()):
    case ctx_0 {
        sync(i_65) -> go36()
        run(t_66) -> chk37(t_66)
    }
halt6(z_11: Reason):
    end stop(z_11) hand(t_6)
rel7():
    t_12: Node = pure view(self_1)
    ok_61: bool = check @rt.object_alive(t_12)
    case ok_61 {
        false() -> bad33()
        true() -> ok35()
    }
ok8(z_14: SceneTree):
    case ctx_0 {
        sync(i_55) -> go30()
        run(t_56) -> chk31(t_56)
    }
halt9(z_15: Reason):
    end stop(z_15)
waiting10(z_18: Ticket[()]):
    case ctx_0 {
        sync(i_45) -> go24()
        run(t_46) -> chk25(t_46)
    }
halt11(z_19: Reason):
    end stop(z_19) hand(t_16)
woke12(z_20: ()):
    case ctx_0 {
        sync(i_31) -> go18()
        run(t_32) -> chk19(t_32)
    }
halt13(z_21: Reason):
    end stop(z_21) hand(t_16)
rel14():
    case ctx_0 {
        sync(i_26) -> go16()
        run(t_27) -> chk17(t_27)
    }
halt15(z_22: Reason):
    end stop(z_22)
go16():
    end ok()
chk17(z_23: &Task):
    plan_24: Empty+Reason = load rt.task_plan(z_23)
    case plan_24 {
        Empty() -> go16()
        Full(r_25) -> halt15(r_25)
    }
go18():
    ask value.drop[Object](t_16) @ℓ {
        done() -> rel14()
    }
chk19(z_28: &Task):
    plan_29: Empty+Reason = load rt.task_plan(z_28)
    case plan_29 {
        Empty() -> go18()
        Full(r_30) -> halt13(r_30)
    }
stopped20(z_33: Reason):
    end stop(z_33) hand(t_16)
halt21(z_36: Reason):
    end stop(z_36) hand(t_16)
go22():
    park z_18 {
        resume(v_34) -> woke12(v_34),
        stop(why_35) -> stopped20(why_35)
    }
chk23(z_37: &Task):
    plan_38: Empty+Reason = load rt.task_plan(z_37)
    case plan_38 {
        Empty() -> go22()
        Full(r_39) -> halt21(r_39)
    }
go24():
    case ctx_0 {
        sync(i_40) -> go22()
        run(t_41) -> chk23(t_41)
    }
chk25(z_42: &Task):
    plan_43: Empty+Reason = load rt.task_plan(z_42)
    case plan_43 {
        Empty() -> go24()
        Full(r_44) -> halt11(r_44)
    }
failed26(z_48: Fault):
    end fault(z_48) hand(t_16)
bad27():
    ask rt.fail.SignalSourceGone(wait_frames#func_13) @wait_frames#func_13 {
        failed(y_49) -> failed28(y_49)
    }
failed28(z_50: Fault):
    end fault(z_50) hand(t_16)
ok29():
    ask task.wait_signal.SceneTree.process_frame(t_16) @wait_frames#func_13 {
        waiting(y_17) -> waiting10(y_17)
        failed(y_47) -> failed26(y_47)
    }
go30():
    t_16: Object = pure view(z_14)
    ok_51: bool = check @rt.object_alive(t_16)
    case ok_51 {
        false() -> bad27()
        true() -> ok29()
    }
chk31(z_52: &Task):
    plan_53: Empty+Reason = load rt.task_plan(z_52)
    case plan_53 {
        Empty() -> go30()
        Full(r_54) -> halt9(r_54)
    }
null32(z_58: Fault):
    end fault(z_58)
bad33():
    ask rt.fail.ObjectFreed(wait_frames#func_10) @wait_frames#func_10 {
        failed(y_59) -> failed34(y_59)
    }
failed34(z_60: Fault):
    end fault(z_60)
ok35():
    ask engine.call.Node.get_tree(t_12) @wait_frames#func_10 {
        ok(y_13) -> ok8(y_13)
        null(y_57) -> null32(y_57)
    }
go36():
    ask value.drop[Object](t_6) @ℓ {
        done() -> rel7()
    }
chk37(z_62: &Task):
    plan_63: Empty+Reason = load rt.task_plan(z_62)
    case plan_63 {
        Empty() -> go36()
        Full(r_64) -> halt6(r_64)
    }
stopped38(z_67: Reason):
    end stop(z_67) hand(t_6)
halt39(z_70: Reason):
    end stop(z_70) hand(t_6)
go40():
    park z_8 {
        resume(v_68) -> woke5(v_68),
        stop(why_69) -> stopped38(why_69)
    }
chk41(z_71: &Task):
    plan_72: Empty+Reason = load rt.task_plan(z_71)
    case plan_72 {
        Empty() -> go40()
        Full(r_73) -> halt39(r_73)
    }
go42():
    case ctx_0 {
        sync(i_74) -> go40()
        run(t_75) -> chk41(t_75)
    }
chk43(z_76: &Task):
    plan_77: Empty+Reason = load rt.task_plan(z_76)
    case plan_77 {
        Empty() -> go42()
        Full(r_78) -> halt4(r_78)
    }
failed44(z_82: Fault):
    end fault(z_82) hand(t_6)
bad45():
    ask rt.fail.SignalSourceGone(wait_frames#func_3) @wait_frames#func_3 {
        failed(y_83) -> failed46(y_83)
    }
failed46(z_84: Fault):
    end fault(z_84) hand(t_6)
ok47():
    ask task.wait_signal.SceneTree.process_frame(t_6) @wait_frames#func_3 {
        waiting(y_7) -> waiting3(y_7)
        failed(y_81) -> failed44(y_81)
    }
go48():
    t_6: Object = pure view(z_4)
    ok_85: bool = check @rt.object_alive(t_6)
    case ok_85 {
        false() -> bad45()
        true() -> ok47()
    }
chk49(z_86: &Task):
    plan_87: Empty+Reason = load rt.task_plan(z_86)
    case plan_87 {
        Empty() -> go48()
        Full(r_88) -> halt2(r_88)
    }
null50(z_92: Fault):
    end fault(z_92)
bad51():
    ask rt.fail.ObjectFreed(wait_frames#func_5) @wait_frames#func_5 {
        failed(y_93) -> failed52(y_93)
    }
failed52(z_94: Fault):
    end fault(z_94)
ok53():
    ask engine.call.Node.get_tree(t_2) @wait_frames#func_5 {
        ok(y_3) -> ok1(y_3)
        null(y_91) -> null50(y_91)
    }
}

script.Tasks.first_node(Ctx, script.Tasks) -> (Node) {
start0(ctx_0: Ctx, self_1: script.Tasks):
    t_2: Node = pure view(self_1)
    ok_51: bool = check @rt.object_alive(t_2)
    case ok_51 {
        false() -> bad26()
        true() -> ok28()
    }
ok1(z_4: SceneTree):
    case ctx_0 {
        sync(i_45) -> go23()
        run(t_46) -> chk24(t_46)
    }
halt2(z_5: Reason):
    end stop(z_5)
waiting3(z_8: Ticket[Node]):
    case ctx_0 {
        sync(i_35) -> go17()
        run(t_36) -> chk18(t_36)
    }
halt4(z_9: Reason):
    end stop(z_9) hand(t_6)
woke5(z_10: Node):
    case ctx_0 {
        sync(i_21) -> go11()
        run(t_22) -> chk12(t_22)
    }
halt6(z_11: Reason):
    end stop(z_11) hand(t_6)
rel7():
    case ctx_0 {
        sync(i_16) -> go9()
        run(t_17) -> chk10(t_17)
    }
halt8(z_12: Reason):
    end stop(z_12)
go9():
    end ok(z_10)
chk10(z_13: &Task):
    plan_14: Empty+Reason = load rt.task_plan(z_13)
    case plan_14 {
        Empty() -> go9()
        Full(r_15) -> halt8(r_15)
    }
go11():
    ask value.drop[Object](t_6) @ℓ {
        done() -> rel7()
    }
chk12(z_18: &Task):
    plan_19: Empty+Reason = load rt.task_plan(z_18)
    case plan_19 {
        Empty() -> go11()
        Full(r_20) -> halt6(r_20)
    }
stopped13(z_23: Reason):
    end stop(z_23) hand(t_6)
halt14(z_26: Reason):
    end stop(z_26) hand(t_6)
go15():
    park z_8 {
        resume(v_24) -> woke5(v_24),
        stop(why_25) -> stopped13(why_25)
    }
chk16(z_27: &Task):
    plan_28: Empty+Reason = load rt.task_plan(z_27)
    case plan_28 {
        Empty() -> go15()
        Full(r_29) -> halt14(r_29)
    }
go17():
    case ctx_0 {
        sync(i_30) -> go15()
        run(t_31) -> chk16(t_31)
    }
chk18(z_32: &Task):
    plan_33: Empty+Reason = load rt.task_plan(z_32)
    case plan_33 {
        Empty() -> go17()
        Full(r_34) -> halt4(r_34)
    }
failed19(z_38: Fault):
    end fault(z_38) hand(t_6)
bad20():
    ask rt.fail.SignalSourceGone(first_node#func_3) @first_node#func_3 {
        failed(y_39) -> failed21(y_39)
    }
failed21(z_40: Fault):
    end fault(z_40) hand(t_6)
ok22():
    ask task.wait_signal.SceneTree.node_added(t_6) @first_node#func_3 {
        waiting(y_7) -> waiting3(y_7)
        failed(y_37) -> failed19(y_37)
    }
go23():
    t_6: Object = pure view(z_4)
    ok_41: bool = check @rt.object_alive(t_6)
    case ok_41 {
        false() -> bad20()
        true() -> ok22()
    }
chk24(z_42: &Task):
    plan_43: Empty+Reason = load rt.task_plan(z_42)
    case plan_43 {
        Empty() -> go23()
        Full(r_44) -> halt2(r_44)
    }
null25(z_48: Fault):
    end fault(z_48)
bad26():
    ask rt.fail.ObjectFreed(first_node#func_5) @first_node#func_5 {
        failed(y_49) -> failed27(y_49)
    }
failed27(z_50: Fault):
    end fault(z_50)
ok28():
    ask engine.call.Node.get_tree(t_2) @first_node#func_5 {
        ok(y_3) -> ok1(y_3)
        null(y_47) -> null25(y_47)
    }
}

script.Tasks.start(Ctx, script.Tasks) -> () {
start0(ctx_0: Ctx, self_1: script.Tasks):
    ask task.start.script.Tasks.wait_frames(ctx_0, self_1) @start#func_4 {
        started(y_2) -> started1(y_2)
        failed(y_46) -> failed32(y_46)
    }
started1(z_3: Task[()]):
    case ctx_0 {
        sync(i_44) -> go30()
        run(t_45) -> chk31(t_45)
    }
halt2(z_4: Reason):
    o_5: Task = pure view(z_3)
    ask task.release(o_5) @ℓ {
        done() -> rel3()
    }
rel3():
    end stop(z_4)
done4():
    case ctx_0 {
        sync(i_37) -> go26()
        run(t_38) -> chk27(t_38)
    }
halt5(z_7: Reason):
    ask task.release(t_6) @ℓ {
        done() -> rel6()
    }
rel6():
    end stop(z_7)
rel7():
    ask task.start.script.Tasks.first_node(ctx_0, self_1) @start#func_10 {
        started(y_8) -> started8(y_8)
        failed(y_32) -> failed25(y_32)
    }
started8(z_9: Task[Node]):
    case ctx_0 {
        sync(i_30) -> go23()
        run(t_31) -> chk24(t_31)
    }
halt9(z_10: Reason):
    o_11: Task = pure view(z_9)
    ask task.release(o_11) @ℓ {
        done() -> rel10()
    }
rel10():
    end stop(z_10)
done11():
    case ctx_0 {
        sync(i_23) -> go19()
        run(t_24) -> chk20(t_24)
    }
halt12(z_13: Reason):
    ask task.release(t_12) @ℓ {
        done() -> rel13()
    }
rel13():
    end stop(z_13)
halt14(z_14: Reason):
    ask task.release(t_12) @ℓ {
        done() -> rel15()
    }
rel15():
    end stop(z_14)
rel16():
    end ok()
go17():
    ask task.release(t_12) @ℓ {
        done() -> rel16()
    }
chk18(z_15: &Task):
    plan_16: Empty+Reason = load rt.task_plan(z_15)
    case plan_16 {
        Empty() -> go17()
        Full(r_17) -> halt14(r_17)
    }
go19():
    case ctx_0 {
        sync(i_18) -> go17()
        run(t_19) -> chk18(t_19)
    }
chk20(z_20: &Task):
    plan_21: Empty+Reason = load rt.task_plan(z_20)
    case plan_21 {
        Empty() -> go19()
        Full(r_22) -> halt12(r_22)
    }
failed21(z_26: Fault):
    ask task.release(t_12) @ℓ {
        done() -> rel22()
    }
rel22():
    end fault(z_26)
go23():
    t_12: Task = pure view(z_9)
    ask task.detach(t_12, self_1) @start#func_15 {
        done() -> done11()
        failed(y_25) -> failed21(y_25)
    }
chk24(z_27: &Task):
    plan_28: Empty+Reason = load rt.task_plan(z_27)
    case plan_28 {
        Empty() -> go23()
        Full(r_29) -> halt9(r_29)
    }
failed25(z_33: Fault):
    end fault(z_33)
go26():
    ask task.release(t_6) @ℓ {
        done() -> rel7()
    }
chk27(z_34: &Task):
    plan_35: Empty+Reason = load rt.task_plan(z_34)
    case plan_35 {
        Empty() -> go26()
        Full(r_36) -> halt5(r_36)
    }
failed28(z_40: Fault):
    ask task.release(t_6) @ℓ {
        done() -> rel29()
    }
rel29():
    end fault(z_40)
go30():
    t_6: Task = pure view(z_3)
    ask task.detach(t_6, self_1) @start#func_6 {
        done() -> done4()
        failed(y_39) -> failed28(y_39)
    }
chk31(z_41: &Task):
    plan_42: Empty+Reason = load rt.task_plan(z_41)
    case plan_42 {
        Empty() -> go30()
        Full(r_43) -> halt2(r_43)
    }
failed32(z_47: Fault):
    end fault(z_47)
}
