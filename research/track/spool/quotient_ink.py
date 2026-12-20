"""Replay a three-bit cyclic tag queue, two live writes and their causal tests.

The small timing weights are for exactly one unread suffix bit. See
quotient_ink.md for the separate all-length construction and its cost.
Positions in this file are moving rays. At tick t, ray j is site t+j.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool import quotient_pace as bank


def triple(word):
    if len(binary(word)) != 3:
        raise ValueError("supply three bits, first head first")
    return tuple(map(int, word))


def commands(word):
    """Generate bit/complement pairs, with two skip commands between pairs."""
    a, b, c = triple(word)
    return f"{a}{1-a}00{b}{1-b}00{c}{1-c}"


def tag(tape, phase, count):
    """Plain source reference, independent of any timing or trajectory."""
    while count and tape:
        tape = tape[1:] + ("1011"[phase] if tape[0] == "1" else "")
        phase = (phase + 1) % 4
        count -= 1
    return tape, phase


def code(word):
    a, b, c = triple(word)
    return [(16, False), (1, not a), (20, not b), (32, not c), (7, True)]


def initial(word):
    v = code(word)
    # Shift the phase separator to ray zero and put a single one to its west.
    return Row("1"+bank.initial(v).data, -1)


def windows(t):
    return [(t, t-953, 1), (t, t-10, 37),
            (t+13, t+13-953, 1), (t+13, t+13-10, 5)]


def change(word, heads, t):
    if len(binary(heads)) != 2:
        raise ValueError("the diagnostic replacement needs both heads")
    return [(t, t+ray) for i, ray in enumerate((8, -5)) if heads[i] != word[i]]


@dataclass(frozen=True)
class Record:
    backend: str
    tick: int
    before: str
    blank: str
    tail: str
    slots: str
    after: str


def replay(word, heads=None, backend="auto"):
    """Run the full row. A specified replacement is a separate intervention."""
    if backend != "python" and not EXE.is_file():
        raise RuntimeError("build orbit_fast to replay the compact row")
    t = bank.contact(code(word))
    flips = [] if heads is None else change(word, heads, t)
    engine, (u, x, v, y) = sample(initial(word), windows(t), backend, flips=flips)
    if int(x[10:18][::-1], 2) != 0x90:
        raise AssertionError("missing contact marker")
    before, blank = x[18]+x[5]+u, x[0]+x[4]
    slots = y[0]+y[4]
    if blank != "00" or slots not in ("00", "10", "11"):
        raise AssertionError("invalid append slots")
    after = v + slots.rstrip("0")
    return Record(engine, t, before, blank, v, slots, after)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", help="three bits, e.g. 101")
    p.add_argument("--heads", help="diagnostic only, replace the two generated heads")
    args = p.parse_args()
    v = commands(args.word)
    w, phase = tag(v, 0, len(v))
    actual = replay(args.word, args.heads)
    issued = args.heads or w[:2]
    post, _ = tag(issued + w[2:], phase, 2)
    print("initial tape", v, "generated", w, "phase", phase)
    print(actual.backend, "contact", actual.tick, "raw input", actual.before)
    print("heads", issued, "blank", actual.blank, "written", actual.slots)
    print("next tape", actual.after, "source expects", post)
    if actual.before != w or actual.after != post:
        raise AssertionError("mismatch with the source")


if __name__ == "__main__":
    main()
