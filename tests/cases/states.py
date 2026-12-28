"""How each case has come out, by its name, for steps.py and run.py: a list in a file, and what is
different since. Totals do not say it: a case can stop to run while another one begins, and two
revisions have cases of their own.

A line of a list is `state | name`. A state that is in neither RIGHT nor WRONG is the reason why
the case did not run.
"""

import collections
import pathlib

GAPS = pathlib.Path(__file__).with_name("gaps.txt")
HIDDEN = "marks behind one of these or a syntax error"
RIGHT = ("whole", "found")
WRONG = ("whole, wrong", "elsewhere", "missed", "too much")
SHOWN = 60


def read(path):
    lines = path.read_text(encoding="utf-8").splitlines() if path.exists() else []
    return {name: state for state, _, name in (l.partition(" | ") for l in lines if l and not l.startswith("#"))}


def write(path, states, *comments):
    lines = [*(f"# {c}" for c in comments), *(f"{state.replace(' | ', ' / ')} | {name}" for name, state in sorted(states.items()))]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def gaps(run, now, accept=False):
    """Whether gaps.txt has under `## RUN` just what the compiler has said in this run that it does not support, and how often."""
    head, *sections = GAPS.read_text(encoding="utf-8").split("## ")
    then = {name: {what: int(n) for n, _, what in (l.strip().partition(" ") for l in rows if l.strip())}
            for name, *rows in (s.splitlines() for s in sections)}
    now = {what.removeprefix("[unsupported] "): n for what, n in now.items() if n}
    if accept:
        then[run] = now
        tables = ("\n".join([f"## {name}", *(f"{n:5} {what}" for what, n in sorted(some.items(), key=lambda w: (-w[1], w[0])))]) + "\n" for name, some in sorted(then.items()))
        GAPS.write_text(head + "\n".join(tables), encoding="utf-8", newline="\n")
    was = then.get(run, {})
    if was == now:
        return True
    print(f"\ngaps.txt has other numbers under {run}. Say why in the commit, and write them with --accept:")
    for what in sorted(was.keys() | now.keys()):
        if was.get(what, 0) != now.get(what, 0):
            print(f"  {was.get(what, 0)} -> {now.get(what, 0)}  {what}")
    return False


def short(state):
    return "right" if state in RIGHT else "wrong" if state.partition(": ")[0] in WRONG else "not run"


def show(title, lines, *, full=False):
    if lines:
        shown = lines if full else lines[:SHOWN]
        print(f"\n{title}:", *(f"  {line}" for line in shown), sep="\n")
        if len(lines) > len(shown):
            print(f"  and {len(lines) - len(shown)} more")


def against(path, now):
    """Compares with the list of another revision: the cases that both have, and beside them those that came and went."""
    then = read(path)
    both = [name for name in now if name in then]
    count = lambda some, of: "{} run, {} right".format(sum(short(of[n]) != "not run" for n in some), sum(short(of[n]) == "right" for n in some))
    print(f"\nagainst {path}, on the {len(both)} cases that both have: {count(both, then)} there, {count(both, now)} here")
    turned = collections.defaultdict(list)
    for name in both:
        if short(then[name]) != short(now[name]):
            turned[short(then[name]), short(now[name])].append(name)
    for (was, is_), names in sorted(turned.items()):
        print(f"  {len(names):4}  {was} there, {is_} here")
        for name in names if (was, is_) != ("not run", "right") else ():
            print(f"        {name}" + (f" ({now[name]})" if is_ == "not run" else ""))
    came, went = [n for n in now if n not in then], [n for n in then if n not in now]
    print(f"  only here: {len(came)} cases, {count(came, now)}; only there: {len(went)} cases, {count(went, then)}")
