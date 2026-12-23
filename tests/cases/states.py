"""How each case has come out, for steps.py and run.py: written to a file, and compared with that of
another revision. Two totals cannot be compared, as each revision has cases of its own.

A state is `right`, `wrong`, or the reason why the case did not run.
"""

import collections


def write(path, states):
    path.write_text("".join(f"{state}\t{key}\n" for key, state in sorted(states.items())), encoding="utf-8", newline="\n")


def against(path, now):
    """Compares the cases that both have one by one, and says which came and went."""
    then = {key: state for state, key in (l.split("\t", 1) for l in path.read_text(encoding="utf-8").splitlines())}
    both = [key for key in now if key in then]
    count = lambda some, of: "{} run, {} right".format(sum(of[k] in ("right", "wrong") for k in some), sum(of[k] == "right" for k in some))
    short = lambda state: state if state in ("right", "wrong") else "not run"
    print(f"\nagainst {path}, on the {len(both)} cases that both have: {count(both, then)} there, {count(both, now)} here")
    turned = collections.defaultdict(list)
    for key in both:
        if short(then[key]) != short(now[key]):
            turned[short(then[key]), short(now[key])].append(key)
    for (was, is_), keys in sorted(turned.items()):
        print(f"  {len(keys):4}  {was} there, {is_} here")
        for key in keys if (was, is_) != ("not run", "right") else ():
            print(f"        {key}" + (f" ({now[key]})" if is_ == "not run" else ""))
    came, went = [k for k in now if k not in then], [k for k in then if k not in now]
    print(f"  only here: {len(came)} cases, {count(came, now)}; only there: {len(went)} cases, {count(went, then)}")
