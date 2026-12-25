"""Play a game whose scripts use the objects of classes in other files.

    python tests/exec/access.py [godot]

account.pet is that of tests/cases/lib, savings.pet extends its class, and keeper.pet makes an
object of each, calls their methods and sets a member. All of it is legal (spec §2.4). What is
refused of Account, and where, is in project_build.py. The project is in build/exec-access/game.

It ends in one of three ways:
ok     every script has a program, and the game prints what the spec gives.
WAIT   the compiler says of some scripts that it does not support them, and finds no error. That
       shows neither that they compile nor that their check is right, so it ends with 1.
FAIL   a legal script gets an error, the build breaks off or leaves a script without a word, or
       the game does something else.

Requires an editor with the script compiler.
"""

import os
import sys

from rebuild import Steps, built, read, reports
from run import GODOT, ROOT, scene

OWN = os.path.join(ROOT, "tests", "exec", "access")
# How the text of a report begins that is no error in the source (Problem.shown, lean/Front/Build.lean).
UNSUPPORTED = "[unsupported] "


def main(godot):
    steps = Steps(godot, "exec-access")
    files = {"account.pet": read(ROOT, "tests", "cases", "lib", "account.pet"), **{name: read(OWN, name) for name in ("savings.pet", "keeper.pet")}}
    for name, text in files.items():
        steps.write(name, text)
    steps.write("keeper.tscn", scene("keeper"))
    steps.begin("keeper")

    code, errors = steps.compile()
    said = reports(errors)
    programs = {name for name in files if built(steps.game, name + "k")}
    ended = "\n".join([f"Godot ends with {code}", *errors])
    answered = programs ^ {script for script, *_ in said} == set(files)
    steps.check(answered and code == int(len(programs) < len(files)), "the build ends by itself, and each script has a program or a report", ended)
    refused = [report for report in said if not report[2].startswith(UNSUPPORTED)]
    if refused:
        steps.check(False, "legal scripts get errors", refused)
    if steps.failures:
        return steps.end()
    if said:
        print("WAIT 1 keeper: not compiled and not played, as the compiler does not support this:", *errors, sep="\n")
        return 1

    prints, errors, _ = steps.play("keeper")
    # Twice the 4 that secret() gives, and the name that was set from outside.
    steps.same("keeper.pet uses the objects of both classes", (prints, errors), ([(0, "8"), (0, "Ann")], []))
    return steps.end()


if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else GODOT))
