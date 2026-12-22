type Item = class bound
request release(Item) take [0] releases { reply() }
contract f(&Item) -> (Unowned[Item]) { ok }
