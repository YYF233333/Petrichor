type Task[R] = class
storage rt.task_plan(Task): Reason ro shared
contract g(Ctx) -> (int) { ok }

g(ctx: Ctx) -> (int) {
    1
}
