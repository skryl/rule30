"""A live zero test selects a repeating rear update and a front subtraction.

Only the initial patch depends on the input. Front measurements use direct
Rule 30 cell samples. Rear and marker measurements use an inverse diagnostic
on the ordinary row at tick 28 to avoid the exponential forward dates.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_growth import MARK
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle import trigger
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_reread import OFFSET, _records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import SIZE, _selector
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import PHASE, RAW, prefix
from research.bobbin.relay.bobbin_relay_rail_twin_joint import boundary, trits
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

ADAPTER = 0x6161aed09ada5807789eaecf24d845c7830a2f2234dfd2c51a6fe96586407ab87ca03d5b679407aea6f0614971a81bfa588d3532899f293d40c45f0a8b8ff94ed2c469b68f76797bb7dc3bf854971df
WIDTH = 635
START = OFFSET + WIDTH
RAY = START + 3*SIZE - 1


@lru_cache(maxsize=1)
def _adapter():
    return _prepare(PHASE, ADAPTER, WIDTH)


def launch(a, b, k, m, depth):
    """After the common guard, append the adapter and a periodic selector."""
    if min(k, m, depth) < 0 or depth > (22+b)*k + 10 + 30*m:
        raise ValueError("invalid repetition count or phase")
    data, n = prefix(a, b, k, m+3, depth+90)
    cut = n+407
    data |= RAW << (n+130) | _records(0) << cut | _adapter() << (cut+OFFSET)
    return Row(f"{data:0{cut+START}b}", 1-START, f"{_selector():0{SIZE}b}"[::-1])


def pair(b):
    """Fixed first count one, variable second count b."""
    return launch(0, b, 1, 0, 32)


def exact(size, i, j):
    if not (0 <= i <= size and 0 <= j <= size):
        raise ValueError("indices outside square")
    row = launch(0, 1, 50*(i+j), 41*(2*size-i-j), 2460*size + 10 - 80*i - 81*j)
    return row, 15498*size + 634


def front_at(bias, m, r):
    if min(bias, m, r) < 0:
        raise ValueError("negative coordinate")
    t = 4828 + 15*bias + 1140*m + 15*r
    return t, t-RAY-SIZE*m


def rear_at(budget, m, r, *, marker=False):
    """The marker date requires r to equal the changed rear count."""
    if budget < 7011 or min(m, r) < 0 or 885+165*m+15*r > budget+SIZE*m:
        raise ValueError("invalid budget or coordinate")
    t = (1 << (budget+SIZE*m)) - 843 - 165*m - 15*r - 14*marker
    return t, t-RAY-SIZE*m


class State(NamedTuple):
    front: int
    rear: int
    original_zero: int


class Reading(NamedTuple):
    debit: int
    changed_zero: int | None
    states: tuple[State, ...]


def observe(row, bias, bound, count, *, backend="auto"):
    """Measure each cut using the 58+11*m reference for the rear."""
    if min(bias, bound, count) < 0 or row.right != "0":
        raise ValueError("expected nonnegative bounds and an empty eastern tail")
    width = row.start + len(row.data) + RAY
    if width < 7011:
        raise ValueError("missing finite input patch")
    debit = (*trigger(bias), 1)
    zero = 824+15*bias, 111+15*bias, 1
    frame = (28, 28-RAY-SIZE*count, width+SIZE*count)
    front = [[(*front_at(bias, m, r), 1) for r in range(bound+1)]
             for m in range(count+1)]
    queries = sorted([frame, zero, debit] + [p for strip in front for p in strip])
    engine, data = sample(row, queries, backend)
    cells = dict(zip(queries, data))
    if cells[debit] == "0":
        return engine, Reading(0, None, ())
    image = int(cells[frame], 2)
    out = []
    for m, strip in enumerate(front):
        a = next((r for r, p in enumerate(strip) if cells[p] == "0"), None)
        if a is None:
            raise ValueError("missing front marker in legal range")
        depth = 58 + 11*m
        trace = trits(image, width+SIZE*m, 15*(depth+bound+m+1))
        q = boundary(trace, PULSE, MARK)
        if not depth <= q <= depth+bound+m:
            raise ValueError("missing rear marker in legal range")
        last = trace[15*q+len(MARK)]
        if last not in "02":
            raise ValueError("bad retained bit")
        out.append(State(a, q-depth, int(last == "0")))
    return engine, Reading(1, int(cells[zero]), tuple(out))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("count", type=int)
    args = parser.parse_args()
    print(observe(pair(args.b), 787, 1, args.count))


if __name__ == "__main__":
    main()
