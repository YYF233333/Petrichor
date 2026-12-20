contract pick(bool) -> (int) take [0] { ok }
block pick start holds [b]

pick(bool) -> (int) {
start(b: bool):
    case b {
        false() -> no()
        true() -> yes()
    }
no():
    end ok(0)
yes():
    end ok(1)
}
