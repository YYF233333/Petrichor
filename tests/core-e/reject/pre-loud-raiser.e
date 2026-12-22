type C = class
storage live(C): bool ro shared
storage up(): bool ro
storage n(C): int pre @live(#0) else Gone empty Unset
request rt.fail.Unset(Site) fails Unset { failed(Fault) fault }
request rt.fail.Gone(Site) fails Gone pre @up() else Gone { failed(Fault) fault }
contract get(C) -> (int) { ok fault }

get(c: C) -> (int) {
    op[load n](c) @get#func_1
}
