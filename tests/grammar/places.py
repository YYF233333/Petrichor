"""Tries what the place of a refusal claims: it is the first word up to which no source can begin.

    python tests/grammar/places.py [SEED [COUNT]]

Damages COUNT (400) of the sources of changes.py as damaged.py does, and for each that is refused

- puts other text behind the refused word: it has to be refused at the same place;
- looks for an end that makes the text before that word a whole source, by adding a word at a time.

The words that it adds come from a short list, so an end that is not found need not be missing: those are listed.
"""

import random
import re
import sys

import changes
import damaged
import reader

STEPS = 14
KEPT = 4


def open_brackets(text):
    source = text.encode()
    count = 0
    for first, last in changes.words(source):
        count += (source[first:last] in (b"(", b"[", b"{")) - (source[first:last] in (b")", b"]", b"}"))
    return count


def longer(text):
    """The text with one more word."""
    line = text[text.rfind("\n") + 1 :]
    depth = re.match(r"\t*", line)[0]
    more = [") ", "] ", "} ", ": ", "x ", "1 ", "x: int ", "= x ", "=x", "else ", "in ", "pass", "var x", "(", "()", "x()", "func", "\n" + depth + "\tpass", "\n" + depth + "pass",
            "\n" + depth + "x", "\n" + depth[1:] + "pass", "\nvar x", "\n" + depth + "var x", "\n" + depth + "\t1: pass", "\n" + depth + "\tget = x", "\n" + depth + "\tvar x: int", "... ", "\"a\"",
            "class_name X", "\n" + depth + "func x(): pass", "(): pass", "\"", "\"\"\"", "'", "0", "x = x", ", ", ".x", ".try_from(", " try_from(x)", "?"]
    return [text + m for m in more] + [text + " " + m for m in more if m[0] not in "\n"]


def ends(texts):
    """For each text whether an end was found that makes it a source."""
    found, frontier = {}, {t: [t] for t in texts}
    for t, result in zip(texts, reader.sources(texts)):
        if not reader.refused(result):
            found[t] = t
    for _ in range(STEPS):
        tried = [(t, new) for t in texts if t not in found for old in frontier[t] for new in longer(old)]
        alive = {}
        for (t, new), result in zip(tried, reader.sources([new for _, new in tried])):
            refusal = reader.refused(result)
            if not refusal:
                found.setdefault(t, new)
            elif refusal[0] >= len(new.rstrip().encode()):
                alive.setdefault(t, []).append(new)
        frontier = {t: sorted(dict.fromkeys(alive.get(t, [])), key=lambda new: (open_brackets(new), len(new)))[:KEPT] for t in texts}
    return found


def main(seed=1, count=400):
    rng = random.Random(seed)
    originals = [s for _, s in changes.originals()]
    originals = [s for s, r in zip(originals, reader.sources(originals)) if not reader.refused(r) and len(s) < 6000 and s.isascii()]
    texts = [damaged.damage(rng.choice(originals), originals, rng)[0].decode() for _ in range(count)]
    refused = [(s, reader.refused(r)) for s, r in zip(texts, reader.sources(texts)) if reader.refused(r)]
    # The refused word, and the blanks of the next line if it is the end of a line.
    tails = []
    for source, (place, _) in refused:
        word = next((last for first, last in changes.words(source.encode()) if first >= place), len(source))
        for tail in ("", " )", "\n\tpass\n", " x x\n", source[: rng.randrange(len(source))]):
            tails.append((source, place, source[:word] + (" " if tail else "") + tail))
    moved = [(s, p, t, r) for (s, p, t), r in zip(tails, reader.sources([t for *_, t in tails])) if (reader.refused(r) or [None])[0] != p]
    print(f"{len(refused)} of {count} refused; {len(tails)} other tails, {len(moved)} of them read or refused elsewhere")
    for source, place, text, result in moved[:10]:
        print(f"  {place} {result[:90]}\n    {text[max(0, place - 60) : place + 60]!r}")
    before = list(dict.fromkeys(source[:place] for source, (place, _) in refused))
    found = ends(before)
    print(f"{len(before)} texts before the refused word; {len(before) - len(found)} for which no end was found")
    for text in before:
        if text not in found:
            print("  " + repr(text[-110:]))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main(*map(int, sys.argv[1:]))
