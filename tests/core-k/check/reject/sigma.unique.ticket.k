type Ticket[X] = class
contract f(Ticket[int]) -> (Ticket[int]) { ok }

f(Ticket[int]) -> (Ticket[int]) {
start0(t_0: Ticket[int]):
    end ok(t_0)
}
