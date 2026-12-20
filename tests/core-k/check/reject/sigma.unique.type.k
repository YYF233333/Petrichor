type A = class
type A = class extends B
type B = class
contract f(A) -> (A) { ok }

f(A) -> (A) {
start0(a_0: A):
    end ok(a_0)
}
