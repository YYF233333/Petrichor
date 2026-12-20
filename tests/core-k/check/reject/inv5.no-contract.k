contract main() -> () { ok }

main() -> () {
start():
    call helper() @L1_1_2 {
        ok() -> done()
    }
done():
    end ok()
}

helper() -> () {
start():
    end ok()
}
