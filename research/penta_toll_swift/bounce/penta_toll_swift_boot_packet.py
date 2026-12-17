"""Fresh reflected runs from one burst packet and a fixed eastern patch."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.penta_toll.eye_latch.penta_toll_eye_latch import STATES
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PERIOD
from research.penta_toll_swift.bounce.penta_toll_swift_boot_down import REFLECT, short_gaps
from research.penta_toll_swift.loop.penta_toll_swift_boot_fifo import tail
from research.penta_toll_swift.loop.penta_toll_swift_boot_loop import capture
from research.penta_toll_swift.solo.penta_toll_swift_boot_solo import Growth, follow, supply
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP, word
from research.general.rule30.rule30 import Row, binary


COMMON = (221, 223, 224, 225, 226, 227, 230)


class Trial(NamedTuple):
    raw: str
    queue: Growth
    pairs: tuple


def header(q, b):
    return bits(PACKETS[STATES[2*q+b]], 8)


@lru_cache(maxsize=4)
def background(backend):
    """A single fixed finite patch. Its 344-step preparation uses no further turns."""
    left = capture("", backend)
    row = Row(left+word(1, 0)+tail(COMMON), 208-len(left))
    assert row.start == -WARMUP
    width = COMMON[-1]+WARMUP+1
    (image,) = sample(row, [(WARMUP, 0, width)], backend)[1]
    assert image[:8] == header(0, 1) and image[29] == "0"
    return image[8:]


def switch(a, backend="auto"):
    """The value on site 29 is 1-A. This is independent of the first packet."""
    if a not in (0, 1):
        raise ValueError("expected a bit")
    east = background(backend)
    return east[:21]+str(1-a)+east[22:]


def install(b, east, turns, backend):
    """The input occupies sites 0 through 7. The fixed western supply ends at -1."""
    if b not in (0, 1) or turns < 1:
        raise ValueError("expected a bit and a positive turn budget")
    binary(east)
    left = supply(turns, backend, REFLECT)
    return Row(left+header(0, b)+east, -len(left))


def trial(b, east, *, turns=9, backend="auto"):
    row = install(b, east, turns, backend)
    points = [(j*PERIOD-WARMUP, -WARMUP, WARMUP+221) for j in range(1, turns+1)]
    points += [(j*PERIOD, 0, 8) for j in range(turns+1)]
    points += [(j*PERIOD+t, i, 1) for j in range(turns)
               for t, i in ((1, 3), (3, 4), (3, 3), (1, 5), (2, 5))]
    points.sort()
    assert min(i-t for t, i, _ in points) == row.start
    values = dict(zip(points, sample(row, points, backend)[1], strict=True))
    reads = str(b)
    q = 0
    sent = []
    alarm = ""
    west = capture("", backend)
    for j in range(turns+1):
        t = j*PERIOD
        if j:
            image = values[t-WARMUP, -WARMUP, WARMUP+221]
            reads += image[-1]
            assert image[:-13] == west and image[-13:] == word(int(reads[-1]), q)
        bit = int(reads[-1])
        assert values[t, 0, 8] == header(q, bit)
        if j < turns:
            low, high, zero = values[t+1, 3, 1], values[t+3, 4, 1], values[t+3, 3, 1]
            assert (low, high, zero) == (str(bit), str(q*(1-bit)), str((1-q)*bit))
            assert values[t+1, 5, 1] == str(1-q*bit) == values[t+PERIOD, 0, 8][5]
            assert values[t+2, 5, 1] == str(q ^ bit)
            sent.append(("0" if low == "1" else "")+(high+zero).replace("0", ""))
            alarm += zero
        q = int(not q or not bit)
    reports = short_gaps(values, turns, 0)
    assert reports == tuple((j+1)*PERIOD+1 for j in range(turns-1)
                            if alarm[j] == reads[j+1] == "1")
    assert reports == tuple((j+1)*PERIOD+1 for j in range(turns-1)
                            if values[j*PERIOD, 0, 8][5] == "0"
                            and values[j*PERIOD+2, 5, 1] == "1"
                            and values[(j+1)*PERIOD+1, 5, 1] == "0")
    queue = follow(reads.translate(str.maketrans("01", "10")), tuple(sent), "1"*(1-b)+"0010")
    return Trial(reads, queue, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=9)
    parser.add_argument("--blank", action="store_true", help="all sites after 7 start low")
    args = parser.parse_args()
    if args.blank:
        for b in range(2):
            print(b, trial(b, "", turns=args.turns), flush=True)
    else:
        for a, b in product(range(2), repeat=2):
            print(a, b, trial(b, switch(a), turns=args.turns), flush=True)
