"""Replay the active Bobbin rotor one source command at a time."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X, Y
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, scan, send

FRONT = "3423421334134"
MIDDLE = "34242014013121010"
BACK = "342403412123"
LINK = ''.join(TABLE[int(i)] for i in FRONT)
BODY = ''.join(TABLE[int(i)] for i in MIDDLE+BACK)
DATES = (340, 360, 350, 349, 595, 607, 364, 385,
         354, 368, 611, 601, 344, 773, 357, 343)
INPUTS = tuple(product(range(2), repeat=2))


def seed(n):
    if n < 0:
        raise ValueError("negative span")
    return BODY+(LINK+BODY)*n


def tape(x, y):
    return BODY[:105]+(X, Y)[x]+BODY[110:115]+(X, Y)[y]+BODY[120:]


def daughter(x, y):
    return BODY[:57]+(Y, X)[x]+BODY[62:67]+(Y, X)[y]+BODY[72:]


class Replay(NamedTuple):
    high: tuple[int, int]
    samples: str
    witness: int
    reason: str
    empty: int | None


def replay(x, y):
    """Stop at exhaustion or at a proved form of permanent survival."""
    high = (106+x, 116+y)
    values = ''
    states = []
    for t, (p, w) in enumerate(SOURCE.states(tape(x, y), 15195)):
        if t < 774:
            states.append((p, w))
        if t in high:
            if w[0] != '1' or TABLE[p] != (Y, X)[x if t == high[0] else y]:
                raise AssertionError("bad command")
        if t == 170 and w != daughter(x, y):
            raise AssertionError("wrong regenerated queue")
        if t < 773:
            continue
        if t == 773:
            values = ''.join(states[k][1][0] for k in DATES)
        if not w:
            return Replay(high, values, t, "empty", t)
        if t % 170 == 0 and w == BODY:
            return Replay(high, values, t, "active return", None)
        q, z = scan(t, w)
        if q == 0 and z and max(z) <= 2:
            return Replay(high, values, t, "fixed or two-sweep cycle", None)
        if q == 4 and z and 3 not in z:
            return Replay(high, values, t, "phase 4, no residue 3", None)
    raise AssertionError("no terminal certificate")


def cut():
    """Track the seven consecutive full generations starting at command 136."""
    time = 136
    for t, (_, w) in enumerate(SOURCE.states(BODY, 986)):
        if t == time:
            yield t, scan(t, w)
            time += len(w)


def phases(start, digits):
    """Independent transducer used for the original search on phase words."""
    end = ''
    for p in start:
        q, digits = send(int(p), digits)
        end += str(q)
    return end, digits


def tiles():
    """Two returning components at their seven successive phases."""
    a = "3144211"
    b = "4212320"
    left, right = (4, 0), (3, 4, 1, 2)
    for _ in range(7):
        yield a, b, left, right
        _, left = send(int(a[0]), left)
        _, right = send(int(b[4]), right)
        a = a[1:]+a[0]
        b = b[1:]+b[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--copies", type=int, default=0)
    args = parser.parse_args()
    s = seed(args.copies)
    states = list(SOURCE.states(s, 170))
    if len(states) != 171 or states[0] != states[-1]:
        raise AssertionError("no raw return")
    print("initial length", len(s), "raw return after 170 commands")
    print("high command phases",
          ''.join(str(p) for p, w in states[:-1] if w[0] == '1'))
    print("short queue sweep dates and write phases",
          [(t, q) for t, (q, _) in cut()])
    trials = {u: replay(*u) for u in INPUTS}
    for u, v in trials.items():
        print("input", u, "writes at", v.high, "witness", v.witness, v.reason)
    print("truth tables in input order 00, 01, 10, 11")
    for i, t in enumerate(DATES):
        print(t, ''.join(trial.samples[i] for trial in trials.values()))


if __name__ == '__main__':
    main()
