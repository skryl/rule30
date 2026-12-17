"""Exact pulse-balance alarm and local countdown writes under ordinary Rule 30."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.chip import watch_head_chip as chip

WORD = "101101011"
PARK = (0, 0)


def install(jobs: chip.Program, initial: int = 0) -> Row:
    return chip.install([*jobs, PARK], initial)


def point(t: int) -> int:
    return -4-(573*t+14430)//1351


def predict(jobs: chip.Program, initial: int = 0) -> int | None:
    """Independent reference semantics. No predictions enter the rule."""
    q = initial
    t, z = 0, 1
    for f, d in jobs:
        q = (f >> (q+2*d)) & 1
        t += 668 if q else 683
        z += 1-2*q
        if z == 0:
            return t
    return None


def read_line(row: Row, end: int, backend: str = "auto", *, flip=None):
    """No strobe. Read the same nine-cell test at every tick."""
    if end < 0:
        raise ValueError("expected a nonnegative observation horizon")
    name, words = sample(row, [(t, point(t), 9) for t in range(end+1)], backend, flip=flip)
    return name, next((t for t, word in enumerate(words) if word == WORD), None)


def replay(jobs: chip.Program, initial: int = 0, backend: str = "auto",
           *, limit: int | None = None) -> tuple[str, int | None]:
    """The horizon bounds replay only. Lean covers the infinite negative case."""
    row = install(jobs, initial)
    end = 683*(len(jobs)+1)+4*173 if limit is None else limit
    name, found = read_line(row, end, backend)
    want = predict(jobs, initial)
    if want is not None and end < want:
        want = None
    if found != want:
        raise AssertionError(("wrong first report", found, want))
    return name, found


@dataclass(frozen=True)
class Write:
    prefix: int
    tick: int
    site: int
    remaining: int
    control: str
    selected: str


def visits(jobs: chip.Program, initial: int = 0, backend: str = "auto") -> list[Write]:
    """Verify each odd prefix, including every 15-tick wait until release.

    At the same ray the lower card returns exactly during each positive
    visit. Release hands it to ordinary execution on the zero visit.
    """
    row = install(jobs, initial)
    pending = [*jobs, PARK]
    q, balance = initial, 1
    checks = []
    events = []
    for n, (f, d) in enumerate(jobs, 1):
        q = (f >> (q+2*d)) & 1
        balance += 1-2*q
        if n % 2:
            when = 668+1351*(n//2)
            j = -962*n
            m, b = next(chip.gates(*pending[n]))
            code = chip.field(chip.DATA[b]+chip.OP[m])[0]
            for k in range(balance//2, -1, -1):
                y = j+when
                pair = "11" if k else "00"
                source = "00" if k else "01"
                checks.extend([((when, y-243, 245), code+source),
                               ((when+1, y, 1), pair[0]),
                               ((when+2, y-1, 1), source[1]),
                               ((when+3, y, 2), pair)])
                events.append(Write(n, when, y, k, pair[0], "left" if k else "right"))
                when += 15
        if balance == 0:
            break
    if checks:
        checks.sort()
        _, observed = sample(row, [w for w, _ in checks], backend)
        for (window, expected), actual in zip(checks, observed, strict=True):
            if actual != expected:
                raise AssertionError(("incorrect probe", window, actual, expected))
    return events


def redirect(row: Row, visit: Write, backend: str = "auto") -> str:
    """Separate diagnostic. Toggle the freshly written control before use."""
    y, t, k = visit.site, visit.tick, visit.remaining
    checks = [(t+1, y, 1), (t+2, y-1, 1), (t+3, y, 2)]
    checks.extend((t+1+15*i, y+15*i, 1) for i in range(1, k+1))
    _, observed = sample(row, checks, backend, flip=(t+1, y))
    expected = [visit.control, visit.control, ("00" if k else "11")]
    expected.extend("0" if i < k else "1" for i in range(1, k+1))
    if observed != expected:
        raise AssertionError(("wrong diagnostic", visit, observed, expected))
    return observed[2]


def serial(n: int, m: int) -> list[tuple[int, int]]:
    if min(n, m) < 0:
        raise ValueError("expected nonnegative run lengths")
    return [(6, 0)]*n+[(6, 1)]+[(6, 0)]*m


def reversed_bit(n: int, m: int, backend: str = "auto") -> tuple[str, int | None]:
    """Separate diagnostic at the generated bit following the unique one."""
    jobs = serial(n, m)
    if n == 0:
        raise ValueError("the reversal must precede exhaustion")
    t = 683*n+668
    j = -962*(n+1)
    row = install(jobs)
    windows = [(t+683*r, j-962*r+t+683*r, 5) for r in range(m+1)]
    flip = t, j+t+3
    _, markers = sample(row, windows, backend, flip=flip)
    if markers != ["01011"]+["01001"]*m:
        raise AssertionError(("wrong diagnostic outputs", markers))
    result = read_line(row, 683*(len(jobs)+1)+4*173, backend, flip=flip)
    if result[1] is not None:
        raise AssertionError(("unexpected diagnostic alarm", result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="0001000")
    parser.add_argument("--tables", help="one hex digit per bit, default all XOR")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    word = binary(args.data)
    codes = "6"*len(word) if args.tables is None else args.tables
    if len(codes) != len(word):
        parser.error("supply one table per data bit")
    program = [(int(f, 16), int(d)) for f, d in zip(codes, word, strict=True)]
    name, result = replay(program, args.initial, args.backend)
    print(name, "unmodified orbit")
    print("prefix   tick    site  remaining  control  selected")
    x = install(program, args.initial)
    probes = visits(program, args.initial, args.backend)
    for p in probes:
        print(f"{p.prefix:6} {p.tick:6} {p.site:7} {p.remaining:10} {p.control:>8}"
              f"  {p.selected}")
    print(f"First report at tick {result}, site {point(result)}" if result is not None
          else "No report in the finite replay")
    if args.diagnostic:
        for p in probes[:2]:
            pair = redirect(x, p, args.backend)
            print(f"Separate copy toggling site {p.site} after tick {p.tick+1}"
                  f" gives pair {pair} two ticks later")
        if not args.initial and set(codes) == {"6"} and word.count("1") == 1 and word[0] == "0":
            i = word.index("1")
            reversed_bit(i, len(word)-i-1, args.backend)
            print(f"Separate copy restoring the generated one to zero at tick {683*i+668}"
                  " has no report in the finite replay")
