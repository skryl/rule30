"""Four-state bank transfer search, delayed action and two direct replays."""
from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# The pair (a, a OR b) takes values (0,0), (0,1) and (1,1).
# Four such trits describe the return minus 1, 2, 3 and 4 ticks.
STATES = ((0, 0, 2, 1), (0, 0, 2, 2), (2, 2, 1, 0), (2, 2, 1, 2))
IDLE = (0, 0, 0, 0)
INPUTS = STATES + (IDLE,)


def lower(signal: tuple[int, ...], initial: int) -> tuple[int, ...]:
    """Verify the column one site to the left on a returning prefix."""
    out = []
    bit = initial
    for q in signal:
        bit ^= q != 0
        out.append(2 if bit else int(q == 2))
    return tuple(out)


def transfer(mask: int, width: int) -> tuple[int, ...]:
    states = INPUTS
    for j in range(width-1, -1, -1):
        states = tuple(lower(s, (mask >> j) & 1) for s in states)
    return tuple(STATES.index(s) for s in states)


def action(op: int, state: int) -> int:
    return (((op >> (4 + (state >> 1))) & 1) << 1) | ((op >> state) & 1)


def signature(op: int) -> tuple[int, ...]:
    return tuple(action(op, s) for s in (0, 1, 2, 3, 0))


@lru_cache(maxsize=1)
def discover() -> tuple[tuple[int, int], ...]:
    """Enumerate distinct joint actions on the four states and the idle end.

    Keep one mask per joint state at each width. Order the two transitions
    by increasing bit so the tie-breaking matches the Lean constants.
    """
    signals = list(product(range(3), repeat=4))
    index = {s: i for i, s in enumerate(signals)}
    steps = [[index[lower(s, b)] for s in signals] for b in (0, 1)]
    start = tuple(index[s] for s in INPUTS)
    active = {start: 0}
    found = {}
    for length in range(1, 47):
        active = {tuple(t[q] for q in s): 2*mask+bit
                  for s, mask in active.items() for bit, t in enumerate(steps)}
        if length in (43, 46):
            for op in range(64):
                goal = tuple(start[j] for j in signature(op))
                if goal in active:
                    found[op] = length, active[goal]
    return tuple(found[i] for i in range(64))


def record(a: int, b: int, c: int) -> int:
    return 0x1B18D98 ^ (0x200*a) ^ (0x28000*b) ^ (0x2080000*c)


def replay(c: int, h: int, *, flip: bool = False, backend: str = "auto"):
    """41-tick finite layout. Site 15 at tick 1 is a diagnostic switch."""
    mask = ((1016728 if c else 1019288) << 3) | ((144 if h else 152) << 25)
    windows = [(1, j, 1) for j in (1, 4, 15)] + [(41, j, 1) for j in (41, 44, 63, 66)]
    name, raw = sample(Row(f"{mask:033b}"[::-1]), windows, backend,
                       flip=(1, 15) if flip else None)
    bits = tuple(map(int, raw))
    gate = (c ^ flip) & h
    assert bits == (0, 0, 1-c, h ^ gate, gate, h, 0), bits
    return name, bits


def long_record(a: int, b: int, c: int, *, backend: str = "auto"):
    """Actual 26-site record on blank tails at an earlier full return."""
    x = Row(f"{record(a,b,c) << 3:029b}"[::-1])
    t = 32768-4
    windows = [(t, t, 1), (t, t+3, 1), (t+4, t+4, len(x.data))]
    name, (parity, y, returned) = sample(x, windows, backend)
    assert (int(parity), int(y), returned) == (a ^ b, b, x.data)
    return name, parity+y


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--long", action="store_true")
    args = parser.parse_args()
    if args.search:
        for op, (width, mask) in enumerate(discover()):
            assert transfer(mask, width) == signature(op)
            print(f"{op:02d}  width {width}  0x{mask:012x}  {signature(op)[:4]}")
    elif args.long:
        for bits in product((0, 1), repeat=3):
            name, result = long_record(*bits)
            print(f"Rule 30 {name}, input {bits}, raw {result}, full return at tick 32768")
    else:
        for c, h in product((0, 1), repeat=2):
            name, raw = replay(c, h)
            _, edit = replay(c, h, flip=True)
            print(f"Rule 30 {name}, mask {c}, trigger {h}, tick 41 site 44 {raw[4]}, "
                  f"separate edit {edit[4]}")


if __name__ == "__main__":
    main()
