contract f(int) -> (int) { ok }

f(int) -> (int) {
start0(n_0: int):
    end ok(n_0)
}

f(int) -> (int) {
start0(n_0: int):
    m_1: int = pure negInt(n_0)
    end ok(m_1)
}
