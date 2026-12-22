type Item = class bound
type Special = class extends Item bound
request release(Item) take [0] releases { reply() }
request make(int) { made(Item) }
request use(Unowned[Item], Item) borrow [1] yields { used(int) }
request eat(Unowned[Item], Item) take [1] yields { eaten(int) }
contract hit(Unowned[Item], int) -> (int) { ok }
contract attack(int) -> (int) { ok }
contract captured(&Item) -> (int) { ok }
contract scoped(int) -> (int) { ok }
contract special(Unowned[Special]) -> (int) { ok }
contract direct(Special) -> (int) { ok }
block attack made1 uses [k_0]
block attack ok2 uses [k_0, z_2, t_3]
block attack ok3 uses [k_0, z_2]
block attack rel4 uses [k_0, z_8]
block captured ok1 uses [item_0]
block scoped made1 uses [k_0]
block scoped used2 uses [k_0, z_2, t_3]
block scoped rel3 uses [k_0, t_3, z_5]
block special ok1 uses [self_0]
block direct ok1 uses [x_0, t_1, t_2]
block direct rel2 uses [z_4]

hit(Unowned[Item], int) -> (int) {
start0(self_0: Unowned[Item], n_1: int):
    end ok(n_1)
}

attack(int) -> (int) {
start0(k_0: int):
    ask make(k_0) @attack#func_1 {
        made(y_1) -> made1(y_1)
    }
made1(z_2: Item):
    t_3: Unowned[Item] = pure view(z_2)
    t_4: Unowned[Item] = pure view(z_2)
    call hit(t_4, 4) @attack#func_4 {
        ok(y_5) -> ok2(y_5)
    }
ok2(z_6: int):
    call hit(t_3, z_6) @attack#func_5 {
        ok(y_7) -> ok3(y_7)
    }
ok3(z_8: int):
    ask release(z_2) @ℓ {
        reply() -> rel4()
    }
rel4():
    end ok(z_8)
}

captured(&Item) -> (int) {
start0(item_0: &Item):
    t_1: Unowned[Item] = pure view(item_0)
    call hit(t_1, 2) @captured#func_2 {
        ok(y_2) -> ok1(y_2)
    }
ok1(z_3: int):
    end ok(z_3)
}

scoped(int) -> (int) {
start0(k_0: int):
    ask make(k_0) @scoped#func_1 {
        made(y_1) -> made1(y_1)
    }
made1(z_2: Item):
    t_3: Unowned[Item] = pure view(z_2)
    ask use(t_3, z_2) @scoped#func_3 {
        used(y_4) -> used2(y_4)
    }
used2(z_5: int):
    ask release(z_2) @ℓ {
        reply() -> rel3()
    }
rel3():
    end ok(z_5)
}

special(Unowned[Special]) -> (int) {
start0(self_0: Unowned[Special]):
    t_1: Unowned[Item] = pure view(self_0)
    call hit(t_1, 3) @special#func_2 {
        ok(y_2) -> ok1(y_2)
    }
ok1(z_3: int):
    end ok(z_3)
}

direct(Special) -> (int) {
start0(x_0: Special):
    t_1: Unowned[Special] = pure view(x_0)
    t_2: Unowned[Item] = pure view(t_1)
    call hit(t_2, 5) @direct#func_3 {
        ok(y_3) -> ok1(y_3)
    }
ok1(z_4: int):
    o_5: Item = pure view(x_0)
    ask release(o_5) @ℓ {
        reply() -> rel2()
    }
rel2():
    end ok(z_4)
}
