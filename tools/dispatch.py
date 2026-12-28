"""Register isolated worktree leases and verify tree-bound handoff evidence. See skills/coordination.md."""

import argparse
import datetime as dt
import json
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath, PureWindowsPath

from check_all import GENERATORS, STEPS, changes as compare_runs, recorded

ROOT = Path(__file__).resolve().parents[1]


def git(root, *args):
    result = subprocess.run(["git", "-C", str(root), *args], capture_output=True)
    if result.returncode:
        raise ValueError(f"{root}: git {args[0]}: {result.stderr.decode(errors='replace').strip()}")
    return result.stdout.decode("utf-8").rstrip("\n")


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def field(row, key):
    value = row[key]
    require(isinstance(value, str) and value.strip(), f"Expected text for {key}")
    return value.strip()


def items(row, key):
    values = row[key]
    require(isinstance(values, list) and all(isinstance(s, str) and s.strip() for s in values), f"Expected list of names for {key}")
    return values


def literal(name):
    path = PureWindowsPath(name)
    require(not path.anchor and not re.search(r'[\\:*?"<>|\x00-\x1f]', name)
            and all(p and not p.endswith((" ", ".")) and p.lower() != ".git" for p in name.split("/")),
            f"{name!r}: use a literal repository path such as src/exec")
    return PurePosixPath(name.casefold())


def clean(root):
    changes = git(root, "status", "--porcelain", "--untracked-files=all")
    require(not changes, f"{root}: unrecorded changes\n{changes[:500]}")


def timing(plan):
    if "deadline" not in plan:
        require("reserve_minutes" not in plan, "reserve_minutes needs deadline")
        return "目标满足即交接。"
    end = dt.datetime.fromisoformat(field(plan, "deadline"))
    reserve = plan.get("reserve_minutes", 20)
    require(end.tzinfo and isinstance(reserve, int) and reserve >= 0, "Use a deadline with time zone and nonnegative reserve_minutes")
    freeze = end - dt.timedelta(minutes=reserve)
    require(freeze > dt.datetime.now(end.tzinfo), f"Already in closeout at {freeze.isoformat()}")
    return f"{freeze.isoformat()} 停止扩展，{end.isoformat()} 前停工，交出已完成、未完和未验证项。"


def checks(names):
    unknown = set(names) - set(STEPS)
    require(not unknown, f"Unknown check_all steps: {sorted(unknown)}")
    required = set(names)
    if "syntax-check" in required:
        required.add("compiler-tests")
    if "compiler-tests" in required:
        required.add("front-test")
    if "compile" in required:
        required.add("corek-trace")
    for gate in ("lake", "scons"):
        if required.intersection(STEPS[STEPS.index(gate) + 1:]):
            required.add(gate)
    if "lake" in required:
        required.update(GENERATORS)
    return [name for name in STEPS if name in required]


def prepare(plan, previous=None):
    extra = set(plan) - {"base", "deadline", "reserve_minutes", "tasks"}
    require(not extra, f"Unknown plan fields {sorted(extra)}")
    base = git(ROOT, "rev-parse", "--verify", "--end-of-options", field(plan, "base") + "^{commit}")
    files = set(git(ROOT, "ls-tree", "-rtz", "--name-only", base).split("\0"))
    time = timing(plan)
    tasks = plan["tasks"]
    require(isinstance(tasks, dict) and tasks, "Expected a nonempty tasks object")
    if previous:
        require({f.parent.name for f in previous.glob("*/job.json")} == set(tasks), "Keep the whole task list when updating scopes")
    used, paths, jobs = {}, {}, {}
    for name, row in tasks.items():
        require(re.fullmatch("[a-z][a-z0-9_-]*", name) and not PureWindowsPath(name).is_reserved(), f"Invalid task id {name!r}")
        extra = set(row) - {"worktree", "slot", "goal", "inputs", "write", "done", "checks", "integration"}
        require(not extra, f"{name}: unknown fields {sorted(extra)}")
        root = (ROOT / field(row, "worktree")).resolve(strict=True)
        top = Path(git(root, "rev-parse", "--show-toplevel")).resolve()
        branch = git(root, "branch", "--show-current")
        slot = field(row, "slot")
        require(root == top and branch, f"{name}: use a worktree with a branch")
        if previous:
            old = read(previous / name / "job.json")
            require((base, str(root), branch, slot) == (old["base"], old["worktree"], old["branch"], old["slot"]),
                    f"{name}: keep the original base, checkout, branch and slot")
            require(git(root, "merge-base", base, "HEAD") == base, f"{name}: no longer based on {base}")
            require(row.get("integration", False) == old["integration"], f"{name}: preserve original role")
        else:
            require(git(root, "rev-parse", "HEAD") == base, f"{name}: expected {base} in {root}")
            clean(root)
        for key in ("worktree", str(root)), ("branch", branch), ("slot", slot):
            other = used.setdefault((key[0], key[1].casefold()), name)
            if other != name:
                raise ValueError(f"{name} and {other} share {key[0]} {key[1]}. Separate them or run in order. See grey/GREY-0006/README.md")
        inputs = items(row, "inputs") if "inputs" in row else []
        for source in inputs:
            literal(source)
            require(source in files and (root / source).exists(), f"{name}: {source} missing from {base} or checkout")
        integration = row.get("integration", False)
        writes = items(row, "write")
        require(isinstance(integration, bool) and integration != bool(writes), f"{name}: give a write scope or use integration")
        for source in writes:
            p = literal(source)
            require((root / source).resolve().is_relative_to(root), f"{name}: {source} points outside checkout")
            for prior, (owner, old_path) in paths.items():
                if p.is_relative_to(prior) or prior.is_relative_to(p):
                    raise ValueError(f"{name} ({source}) and {owner} ({old_path}) overlap. Assign one writer. See grey/GREY-0006/README.md")
            paths[p] = name, source
        job = dict(base=base, branch=branch, worktree=str(root), slot=slot, inputs=inputs, write=writes,
                   new=[p for p in writes if p not in files], integration=integration,
                   checks=checks(items(row, "checks")) if "checks" in row else [])
        for text_key in ("goal", "done"):
            if text_key in row:
                job[text_key] = field(row, text_key)
        jobs[name] = job
    return jobs, time


def snapshot(root, ref):
    require(re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", ref), f"Record the full commit or tree id at observation time, got {ref!r}")
    return git(root, "rev-parse", "--verify", ref + "^{tree}")


def close(job, reviewed, tested, result, against, includes):
    root = Path(job["worktree"])
    require(git(root, "branch", "--show-current") == job["branch"], f"Expected branch {job['branch']} in {root}")
    clean(root)
    base = job["base"]
    head = git(root, "rev-parse", "HEAD")
    require(git(root, "merge-base", base, head) == base, f"{head} does not descend from {base}")
    tree = snapshot(root, head)
    paths = git(root, "diff", "--no-renames", "--name-only", "-z", base, head).split("\0")[:-1]
    require(paths, f"No changes since {base}")
    if job["integration"]:
        require(includes, "List each approved checkpoint with --include COMMIT")
        for ref in includes:
            snapshot(root, ref)
            require(ref != base and git(root, "merge-base", head, ref) == ref, f"Candidate missing {ref}")
        extra = git(root, "rev-list", "--no-merges", head, "--not", base, *includes)
        require(not extra, f"Unassigned commits in integration: {extra}")
        print("Review merge resolutions separately.")
    else:
        require(not includes, "--include is for integration only")
        for path in paths:
            require(any(path == w or path.startswith(w + "/") for w in job["write"]), f"{path} outside assigned scope {job['write']}")
    if reviewed is not None:
        require(snapshot(root, reviewed) == tree, f"Reviewed {reviewed}, delivering tree {tree}. Review the difference")
    if result:
        run = read(result)
        required = checks(job["checks"] or run["steps"])
        require(required, "Empty run")
        observed = recorded(result.parent, run, required)
        require(observed.tree == tree, f"Run {observed.tree}, delivering {tree}")
        if against is not None:
            before = recorded(against, read(against / "result.json"), required)
            status = compare_runs(before, observed, required)
            require(status == 0, f"Regression or incomplete baseline comparison against {against} (exit {status})")
        else:
            for name in required:
                code = observed.steps[name]
                require(code == 0, f"{name}: exit {code}")
        print("Failed:", [name for name, code in run["steps"].items() if code], "Not run:", run["not run"])
    else:
        require(against is None, "--against requires --result")
        require(not job["checks"], f"Supply --result for {job['checks']}")
        require(snapshot(root, tested) == tree, f"Tested {tested}, delivering tree {tree}. Repeat affected checks")
    print(f"{head} tree {tree} matches supplied evidence. Verify observations and omissions before acceptance.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    start = sub.add_parser("prepare", help="check a plan and record isolated lane leases")
    start.add_argument("plan", type=Path)
    start.add_argument("--update", type=Path, help="previous .lanes directory for a scope change after work started")
    start.add_argument("--check", action="store_true", help="preview only")
    finish = sub.add_parser("close", help="compare a handoff with the agreed scope and observations")
    finish.add_argument("lane", type=Path)
    finish.add_argument("--reviewed", help="optional full commit or tree id verified by an independent reviewer")
    finish.add_argument("--include", action="append", help="full approved checkpoint id, repeat for integration")
    finish.add_argument("--against", type=Path, help="baseline check_all run folder for monotonic non-regression")
    evidence = finish.add_mutually_exclusive_group(required=True)
    evidence.add_argument("--tested", help="full commit or tree id for a manual run")
    evidence.add_argument("--result", type=Path, help="check_all result.json")
    args = parser.parse_args()
    try:
        if args.action == "close":
            manifest = args.lane if args.lane.name == "job.json" else args.lane / "job.json"
            close(read(manifest), args.reviewed, args.tested, args.result, args.against, args.include)
            return
        jobs, time = prepare(read(args.plan), args.update)
        folder = args.plan.with_suffix(".lanes")
        if not args.check:
            folder.mkdir()
            for name, job in jobs.items():
                lane = folder / name
                lane.mkdir()
                (lane / "job.json").write_text(json.dumps(job, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        print("预演" if args.check else folder, time)
        for name, job in jobs.items():
            scope = "集成" if job["integration"] else "写入 " + "、".join(job["write"])
            print(f"{name}　{scope}，构建槽 {job['slot']}", *job["new"])
    except (KeyError, TypeError, ValueError, OSError) as error:
        hint = "\ngrey/GREY-0007/README.md" if args.action == "close" else ""
        sys.exit(f"{args.action}: {error}{hint}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    main()
