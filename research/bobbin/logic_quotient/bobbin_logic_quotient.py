"""Address one of five independent registers on the literal Bobbin source."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import (
    control, convert, deposit,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import (
    SOURCE, State, scan,
)
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import encode, step

ENTRY = (4, 4, 2, 4, 4, 4, 4, 4, 0)
ROUTE = (4, 1, 1, 0, 0, 1, 1, 2)
CELL = tuple(map(int, "1101122122332334434400400"))
ORDER = ((1, 0, 4, 3, 2), (2, 1, 0, 4, 3))
PADDING = ((1, 4, 4, 3, 1), (1, 4, 4, 2, 2))
BUMP = (1, 3, 2, 0, 2)


class Replay(NamedTuple):
    input_bits: int
    quotient: int
    erased_phase: int | None
    high_date: int
    high_phase: int
    appendant: str


def widths(k, data):
    """Physical order and calibration. These never depend on the address."""
    i = int(k > 0)
    return tuple(data[j]+pad for j, pad in zip(ORDER[i], PADDING[i]))


@cache
def fixed(k):
    stem = ENTRY
    if k:
        stem += (0,) + (ROUTE+(4,))*(k-1) + ROUTE
    drive = stem + ((4,) if k else (0,))
    return (convert((4,)*len(drive), drive, (4,)),
            control(stem), deposit(len(stem), (3,)))


def program(k, address, data):
    """The address and the five registers are each installed once."""
    if k < 0 or address < 0 or len(data) != 5 or min(data) < 0:
        raise ValueError("expected nonnegative k, address and five register values")
    left, guard, spacer = fixed(k)
    store = sum(((1,)*m + spacer for m in widths(k, data)), ())
    return encode(left + (4,)*address + guard + store)


def fired(k, n, data):
    """An independent prediction checked after actual binary sweeps."""
    q = (n + (4 if k else 0)) % 5
    row = sum((((q+2+j) % 5,)*m for j, m in enumerate(widths(k, data))), ())
    word = (4,) + CELL*(n//5) + CELL[:5*(n % 5)] + row
    return State(q, word)


def replay(k, address, data, erase=None):
    """Replay from the literal installation to the first addressed write.

    The optional intervention clears one generated high in a specified
    nonempty bank. All earlier commands and all later rules are unchanged.
    """
    tape = program(k, address, data)
    if address % 5**k:
        raise ValueError("the first k divisions require an exact multiple of 5**k")
    if erase is not None and (erase not in range(5) or not data[erase]):
        raise ValueError("choose a nonempty register for the intervention")
    size = len(tape)
    t = 0
    for _ in range(2 + 9*k + 10):
        t, tape = step(t, tape)
    n = address // 5**k
    state = scan(t, tape)
    if state != fired(k, n, data):
        raise AssertionError("wrong quotient, address or generated banks")

    removed = None
    if erase is not None:
        j = ORDER[int(k > 0)].index(erase)
        rank = 1 + 5*n + sum(widths(k, data)[:j])
        site = next(i for r, i in enumerate(i for i, c in enumerate(tape) if c == '1')
                    if r == rank)
        removed = (t+site) % 5
        if (removed == 3) != (erase == n % 5):
            raise AssertionError("the wrong bank has phase three")
        tape = tape[:site] + '0' + tape[site+1:]
        data = tuple(v-(i == erase) for i, v in enumerate(data))
        if scan(t, tape) != fired(k, n, data):
            raise AssertionError("the edit changed another high")

    for _ in range(2):
        t, tape = step(t, tape)
    offset = tape.index("1")
    if offset != BUMP[state.write]:
        raise AssertionError("wrong leading zeros")
    steps = list(SOURCE.states(tape, offset+1, t % 5))
    p, before = steps[offset]
    _, after = steps[offset+1]
    if p != data[n % 5] % 5 or before[0] != "1" or after != before[1:] + SOURCE.rules[p]:
        raise AssertionError("wrong high command or appendant")
    return Replay(size, n//5, removed, t+offset, p, after[len(before)-1:])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("address", type=int)
    parser.add_argument("data", type=int, nargs=5)
    parser.add_argument("--k", type=int, default=0)
    parser.add_argument("--erase", type=int, choices=range(5))
    args = parser.parse_args()
    print(replay(args.k, args.address, args.data, args.erase))
