request rt.fail.Gone(Site) fails Gone { failed(Fault) fault }
request rt.fail.Gone2(Site) fails Gone { failed(Fault) fault }
contract f(int) -> (int) { ok }

f(int) -> (int) {
start0(n_0: int):
    end ok(n_0)
}
