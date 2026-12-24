"""A rear zero read writes a front marker and retains both train magnitudes.

The forward orbit uses a fixed western wire and signed arithmetic words.
The rear diagnostics use finite inverse scans of one sampled prefix. Their
exponential ordinary forward dates are computed separately, never replayed.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_twin_gated import TICKS, WIDTH, record
from research.bobbin.relay.bobbin_relay_rail_twin_joint import boundary, trits
from research.bobbin.relay.bobbin_relay_rail_twin_stage import (
    BEFORE, END, H, HEAD, LEAD, PULSE, _decode, _prepare, program,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

STEM = 0x14971D0890498813532899F2F76FB8760
RAW = 0x1E5EEDF70EFE161AED09ADA5807789EADB3CBDDBEE1D830A930E844824C677E3FD70F9
PHASE = PULSE + PULSE[:13]
REAR = ("22210221020222120", "02021212121212")


@lru_cache(maxsize=4)
def command(code):
    return _prepare(PHASE, record(code, prepared=False), WIDTH)


@lru_cache(maxsize=16)
def prefix(a, b, k, m, depth):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    if min(k, m, depth) < 0 or depth > (22+b)*k + 10 + 30*m:
        raise ValueError("invalid repetition count or phase")
    raw, width = program(k, m)
    n = H + width
    block = _prepare(BEFORE, raw | STEM << width, width + 130)
    x = (HEAD ^ (a << 28) ^ (b << 11)) | block << H
    for _ in range(13):
        x ^= (x << 1) | (x << 2)
    return scans(x, n + 130, 15*depth + 28), n


def launch(a, b, k, m, depth, codes=("10",), tail="11"):
    """The common 277-ray wire occupies sites 1 through 277."""
    data, n = prefix(a, b, k, m, depth)
    data |= RAW << (n + 130)
    for r, code in enumerate(codes):
        data |= command(code) << (n + 407 + WIDTH*r)
    size = n + 407 + WIDTH*len(codes)
    return Row(f"{data:0{size}b}", 1 - WIDTH*len(codes), f"{command(tail):0{WIDTH}b}"[::-1])


def pair(a, b, k, codes=("10",), tail="11"):
    return launch(a, b, k, 0, 22*k + 10, codes, tail)


def exact(size, i, j, codes=("10",), tail="11"):
    """Return the exact-square row and its common count displacement."""
    if not (0 <= i <= size and 0 <= j <= size):
        raise ValueError("indices outside square")
    row = launch(0, 1, 50*(i+j), 41*(2*size-i-j),
                 2460*size + 10 - 80*i - 81*j, codes, tail)
    return row, 15498*size + 67


def alarm(k, bias=0):
    if k < 0 or bias < 0:
        raise ValueError("invalid visit or bias")
    return 1663 + 15*bias + TICKS*k, 15*bias - 294 - 593*k


def monitor(row, length, bias=0, *, backend="auto"):
    if length < 1:
        raise ValueError("expected a positive length")
    engine, data = sample(row, [(*alarm(k, bias), 1) for k in range(length)], backend)
    return engine, "".join(data)


def rear_date(budget, r):
    """The equivalent forward read is exponential. Use inverse scans for replay."""
    if budget < 357 or r < 0:
        raise ValueError("invalid width budget or index")
    tick = (1 << (budget + 15*r)) - 44 - 15*r
    return tick, tick + 1


class Reading(NamedTuple):
    front: int
    old_marker: int
    rear: int
    pin: int
    first_tick: int
    saved_rear: int
    rear_marker: int
    visits: tuple[tuple[int, int], ...]


def observe(row, length, bound, bias=0, *, backend="auto"):
    """Read both sides before and after transfer, then inspect the arithmetic.

    Bound the logical count after subtracting the bias and the full rear
    count for this optional diagnostic. The debit monitor needs no bound.
    """
    if length < 1 or min(bound, bias) < 0:
        raise ValueError("invalid diagnostic range")
    cut = row.start + len(row.data) - 1
    n = cut - 407
    if n < 2:
        raise ValueError("missing input")
    frame = 28, 29, cut
    tick = 313 + 15*bias
    shifted = tick, tick+1, cut
    ahead = [(t, t+408, 2) for t in range(28, 28+15*(bound+bias)+9)]

    def read(k, r, mark):
        t = tick + TICKS*k + 15*r + 5*mark
        return t, t - WIDTH*k + 1 + mark, 1

    pins = [(0, 279, 1), (1, 278, 1)]
    queries = sorted([frame, shifted] + pins + ahead +
                     [read(k, r, mark) for k in range(length)
                      for r in range(bound+k+1) for mark in (0, 1)] +
                     [(*alarm(k, bias), 1) for k in range(length)])
    engine, data = sample(row, queries, backend)
    cells = dict(zip(queries, data))
    trace = "".join("2" if cells[w][0] == "1" else cells[w][1] for w in ahead)
    i, a = _decode(trace, PULSE[::-1], LEAD)
    j = boundary(trits(int(cells[frame], 2), n, 15*bound + len(END)), PULSE, END)
    displacement = 23 + bias
    old = trits(int(cells[shifted], 2), cut, 15*(displacement+bound) + 17)
    saved = next((r for r in range(bound+1)
                  if old[15*(r+displacement)+11] == "2"), None)
    if saved is None:
        raise ValueError("missing rear terminal")
    count, tag = _decode(old, PULSE, REAR)
    if count != saved + displacement:
        raise ValueError("inconsistent rear diagnostic")
    visits = []
    for k in range(length):
        for r in range(bound+k+1):
            if cells[read(k, r, 0)] == "0":
                visits.append((r, int(cells[read(k, r, 1)])))
                break
        else:
            raise ValueError("missing front terminal")
        if cells[(*alarm(k, bias), 1)] == "0":
            break
    return engine, Reading(i, a, j, int(cells[pins[0]]), int(cells[pins[1]]),
                           saved, tag, tuple(visits))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--a", type=int, default=0, choices=(0, 1))
    args = parser.parse_args()
    row = pair(args.a, args.b, 1)
    print(observe(row, 3, 4, bias=220))
    print(monitor(row, 3, bias=220))


if __name__ == "__main__":
    main()
