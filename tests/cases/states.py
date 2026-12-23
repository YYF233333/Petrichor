"""How each case has come out, by its name, for steps.py and run.py: a list in a file, and what is
different since. Totals do not say it: a case can stop to run while another one begins, and two
revisions have cases of their own.

A line of a list is `state | name`. A state that is in neither RIGHT nor WRONG is the reason why
the case did not run.
"""

import collections

RIGHT = ("whole", "cut", "found")
WRONG = ("whole, wrong", "cut, wrong", "elsewhere", "missed", "too much")
SHOWN = 60


def read(path):
    lines = path.read_text(encoding="utf-8").splitlines() if path.exists() else []
    return {name: state for state, _, name in (l.partition(" | ") for l in lines if l and not l.startswith("#"))}


def write(path, states, *comments):
    lines = [*(f"# {c}" for c in comments), *(f"{state.replace(' | ', ' / ')} | {name}" for name, state in sorted(states.items()))]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


def short(state):
    return "right" if state in RIGHT else "wrong" if state in WRONG else "not run"


def changes(listed, now):
    """[(name, was, is)] of all that is not as the list has it, None for what is not there."""
    return [(name, listed.get(name), now.get(name)) for name in sorted({*listed, *now}) if listed.get(name) != now.get(name)]


def show(title, lines):
    if lines:
        print(f"\n{title}:", *(f"  {line}" for line in lines[:SHOWN]), sep="\n")
        if len(lines) > SHOWN:
            print(f"  and {len(lines) - SHOWN} more")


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
