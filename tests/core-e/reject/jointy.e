contract f(int) -> (int) { ok }

f(k: int) -> (int) {
    join {
        done(p: (int, int)) = return(k)
    } in
    return(k)
}
