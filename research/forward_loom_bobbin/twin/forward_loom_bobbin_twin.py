"""Check data-independent command numbers on actual Bobbin source runs.

The accompanying Lean proof supplies the moving Rule 30 interpretation.
This replay executes the five binary rules and the residue FIFO independently.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, P, X, Y, Z
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import blocks
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, load, scan, send
from research.general.rule30.rule30 import binary

RECORDS = X, P, Z
WRITES = P, Z, X
OFFSETS = 1, 0, 3


class Sweep(NamedTuple):
    cycle: int
    stage: int
    start: int
    tape: str
    choices: tuple


def seed(bits):
    """Complementary pairs, then four zeros, with no per-pass instructions."""
    return load("".join(("01", "10")[int(b)] for b in binary(bits)), 4)


def cursor(n, m, j, i):
    """Sample the decision for bit i in sweep j of cycle m, zero based."""
    if m < 0 or j not in range(3) or i not in range(n):
        raise ValueError("invalid cycle, sweep or bit index")
    start = 10*n + 4 + 15*n*m*(m+3)//2
    return start + 5*(m+2)*(n*j+i) + 5*m + OFFSETS[j]


def advance(t, w, slots=()):
    """Execute exactly one generation and check the actual appendant at each slot."""
    before = scan(t, w)
    rows = SOURCE.states(w, len(w), t % 5)
    phase, current = next(rows)
    choices = []
    for k, (nxt, after) in enumerate(rows, t):
        if k in slots:
            tail = current[1:]
            if not after.startswith(tail):
                raise AssertionError(("tail", k))
            choices.append((k, current[0], after[len(tail):]))
        current, phase = after, nxt
    end = t+len(w)
    if phase != end % 5 or scan(end, current) != send(*before):
        raise AssertionError(("FIFO", t, w, current))
    return end, current, tuple(choices)


def replay(bits, cycles):
    """Every stored bit is read three times per cycle at predetermined commands."""
    if cycles < 0:
        raise ValueError("negative cycle count")
    n = len(bits)
    t, w, _ = advance(0, seed(bits))
    for m in range(cycles):
        for j, r in enumerate(RECORDS):
            want = "".join(Y*m + (r+Y if b == "1" else Y+r) for b in bits)
            if w != want:
                raise AssertionError(("queue", m, j, w, want))
            slots = {cursor(n, m, j, i) for i in range(n)}
            end, new, seen = advance(t, w, slots)
            expected = tuple((cursor(n, m, j, i), b, WRITES[j] if b == "1" else "")
                             for i, b in enumerate(bits))
            if seen != expected:
                raise AssertionError(("writes", seen, expected))
            yield Sweep(m, j, t, w, seen)
            t, w = end, new


def delayed(bits, levels):
    """Recover an arbitrary word after a prescribed number of whole generations."""
    if levels < 1:
        raise ValueError("expected at least one generation")
    layers = [binary(bits).replace("1", "3")]
    for _ in range(levels):
        layers.append(layers[-1].replace("3", "333033"))
    w = blocks(layers.pop())
    t = 0
    while layers:
        t, w, _ = advance(t, w)
        want = "".join(P if b == "0" else B+"00000" for b in layers.pop())
        if w != want or t % 5:
            raise AssertionError(("level", t, w, want))
    slots = []
    pos = t
    for b in bits:
        slots.append(pos)
        pos += 5 if b == "0" else 10
    _, _, choices = advance(t, w, set(slots))
    expected = tuple((k, "1", P) if b == "0" else (k, "0", "")
                     for b, k in zip(bits, slots, strict=True))
    if choices != expected:
        raise AssertionError(("delayed", choices, expected))
    return t, w, choices


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--cycles", type=int, default=3)
    parser.add_argument("--levels", type=int)
    args = parser.parse_args()
    if args.levels is None:
        for row in replay(args.bits, args.cycles):
            print(row.start, "length", len(row.tape), "decisions", row.choices)
    else:
        print(delayed(args.bits, args.levels))
