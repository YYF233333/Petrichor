storage W(): bool
storage G(): bool ro pre @R() else Gone
storage W(): bool
storage R(): bool ro
request rt.fail.Gone(Site) fails Gone { failed(Fault) fault }
contract main() -> () { ok }
block main known facts [@R()]

main() -> () {
start0():
    x_0: bool = check @R()
    old_1: Empty+bool = swap W(Empty)
    case x_0 {
        false() -> done()
        true() -> known()
    }
known():
    y_2: Empty+bool = load G()
    end ok()
done():
    end ok()
}
