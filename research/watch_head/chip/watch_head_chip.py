"""A Rule 30 pulse evaluating arbitrary Boolean instructions in sequence."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product
from typing import Sequence

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.lift.watch_head_lift import BELTS

# A carrier letter changes the phase observed at the next cut. Its word is
# indexed by the output phase. The letters run from high sites to low ones.
LETTERS = {
    "A": (30, 1, BELTS),
    "B": (12, 12, (509, 2306, 1987, 3122, 815, 2800, 1292, 3787,
                   316, 483, 282, 3541, 2602, 1461, 3658)),
    "C": (7, 6, (13, 10, 109, 82, 47, 112, 12, 75, 60, 99, 26, 85, 42, 117, 10)),
}
DATA = ("ABACC", "ABCCA")
OP = ("BABCBBAAB", "BACBBBAAB", "BBCABABAB", "BCBABBAAB")
PACE = "ABCCBACCCAABAB"
SITES = (109, 106, 50, 135)
ALARM = "10110101"

Program = Sequence[tuple[int, int]]


def field(letters: str, phase: int = 8) -> tuple[str, int]:
    """A string in increasing spatial order and the outgoing idle phase."""
    words = []
    for c in letters:
        width, delta, words_by_phase = LETTERS[c]
        phase = (phase-delta) % 15
        words.append(f"{words_by_phase[phase]:0{width}b}")
    return "".join(words)[::-1], phase


LEFT = field(PACE*15)[0][::-1]


def act(mode: int, q: int, d: int) -> int:
    return (q, 1-q, 1 ^ q ^ d, q & d)[mode]


def compile_tables() -> dict[int, tuple[int, int, int]]:
    """Find the first triple of opcodes for each truth table by enumeration."""
    out = {}
    for a, b, c in product(range(4), repeat=3):
        f = 0
        for d, q in product(range(2), repeat=2):
            y = act(c, act(b, act(a, q, d), 1-d), 1-d)
            f |= y << (q+2*d)
        out.setdefault(f, (a, b, c))
    return out


TABLES = compile_tables()


def gates(f: int, d: int):
    if f not in TABLES or d not in (0, 1):
        raise ValueError("expected a truth table from 0 to 15 and one data bit")
    return zip(TABLES[f], (d, 1-d, 1-d), strict=True)


def install(jobs: Program, initial: int = 0) -> Row:
    if initial not in (0, 1):
        raise ValueError("expected one initial bit")
    cards = []
    for f, d in jobs:
        cards.extend(DATA[z]+OP[m] for m, z in gates(f, d))
        cards.append(PACE)
    cards.extend([PACE] * (-len(jobs) % 15))
    bits, phase = field("".join(cards))
    if phase != 8:
        raise AssertionError("misaligned left background")
    return Row(bits+f"010{int(initial)}1", -len(bits), LEFT, "0")


@dataclass(frozen=True)
class Output:
    instruction: int
    table: int
    data: int
    source: int
    result: int
    tick: int
    site: int


def signature(pair: str) -> tuple[int, int]:
    return int(pair[0]), int("1" in pair)


def replay(jobs: Program, initial: int = 0, backend: str = "auto",
           *, toggle: int | None = None) -> tuple[str, list[Output]]:
    """Check all active fields and every tick at each outgoing joint.

    One exact Rule 30 orbit supplies all observations. A non-None toggle
    requests a separate diagnostic run with just the incoming raw bit of
    the given zero-based instruction flipped immediately after sampling.
    """
    row = install(jobs, initial)
    if toggle is not None and not 0 <= toggle < len(jobs):
        raise ValueError("expected a valid instruction number")
    checks = []
    arrivals = []
    results = []
    flip = None
    q = int(initial)
    t = j = 0
    checks.append(((0, 0, 5), f"010{q}1"))
    for i, (f, d) in enumerate(jobs):
        observed = q
        if toggle == i:
            flip = (t, j+t+3)
            q = 1-q
        source = q
        for m, z in (*gates(f, d), (None, None)):
            bits, p = field(PACE if m is None else DATA[z]+OP[m])
            width = len(bits)
            if m is None:
                duration = 158 if q else 173
            else:
                if int(bits[161]) != z or [k for k, s in enumerate(SITES)
                                           if bits[s] == "1"] != [m]:
                    raise AssertionError(("invalid literal fields", bits))
                duration = 170
                q = act(m, q, z)
            j -= width
            checks.append(((t, j+t, width+5), bits+f"010{observed}1"))
            arrivals.extend(((t+r, j+t+r, 2), (p+r) % 15, r == duration)
                            for r in range(duration+1))
            t += duration
            observed = q
        if q != ((f >> (source+2*d)) & 1):
            raise AssertionError(("compiler mismatch", i, f, d, source, q))
        checks.append(((t, j+t, 5), f"010{q}1"))
        results.append(Output(i, f, d, source, q, t, j+t+3))
    windows = [c[0] for c in checks] + [a[0] for a in arrivals]
    order = sorted(range(len(windows)), key=lambda k: windows[k][0])
    engine, values = sample(row, [windows[k] for k in order], backend, flip=flip)
    for k, value in zip(order, values, strict=True):
        if k < len(checks):
            w, expected = checks[k]
            if value != expected:
                raise AssertionError(("wrong physical word", w, value, expected))
        else:
            w, p, arrived = arrivals[k-len(checks)]
            ambient = (BELTS[p] & 1, int(bool(BELTS[p] & 3)))
            if (signature(value) != ambient) != arrived:
                raise AssertionError(("wrong departure time", w, value, p, arrived))
    return engine, results


def answer(jobs: Program, initial: int = 0) -> tuple[int, int]:
    t, q = 0, int(initial)
    for f, d in jobs:
        q = (f >> (q+2*d)) & 1
        t += 668 if q else 683
    return t, q


def finish(jobs: Program, initial: int = 0) -> int:
    """Proved positive witness time, used only to bound finite replay."""
    t, _ = answer(jobs, initial)
    return t+158*(256-962*len(jobs)+t+37*t//79)


def first_alarm(jobs: Program, initial: int = 0, backend: str = "auto",
                *, limit: int | None = None) -> tuple[str, int | None]:
    row = install(jobs, initial)
    last = finish(jobs, initial) if limit is None else limit
    if last < 0:
        raise ValueError("expected a nonnegative horizon")
    engine, rows = sample(row, [(t, -260-37*t//79, 8) for t in range(last+1)], backend)
    when = next((t for t, bits in enumerate(rows) if bits == ALARM), None)
    elapsed, q = answer(jobs, initial)
    if when is not None and (when < elapsed or not q):
        raise AssertionError(("spurious report", when))
    if last >= finish(jobs, initial) and q and rows[finish(jobs, initial)] != ALARM:
        raise AssertionError("missing positive witness")
    return engine, when


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="10110")
    parser.add_argument("--tables", help="one hex digit per bit, default all XOR")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--toggle", type=int, help="diagnostic flip before instruction i")
    parser.add_argument("--alarm", action="store_true")
    args = parser.parse_args()
    word = binary(args.data)
    codes = "6"*len(word) if args.tables is None else args.tables
    if len(codes) != len(word):
        parser.error("supply one table per data bit")
    if args.alarm and args.toggle is not None:
        parser.error("alarm replay requires the unedited orbit")
    program = [(int(f, 16), int(d)) for f, d in zip(codes, word, strict=True)]
    name, log = replay(program, args.initial, args.backend, toggle=args.toggle)
    print(name, "unmodified" if args.toggle is None else "diagnostic copy")
    print("index table data input result    tick    site")
    for out in log:
        print(f"{out.instruction:5} {out.table:5x} {out.data:4} {out.source:5}"
              f" {out.result:6} {out.tick:7} {out.site:7}")
    if args.alarm:
        _, tick = first_alarm(program, args.initial, args.backend)
        end = finish(program, args.initial)
        print(f"First alarm at tick {tick}" if tick is not None
              else f"No alarm in ticks 0 through {end}")
