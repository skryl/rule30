"""A fixed site-3 zero test on the decrement station's unaltered Rule 30 orbit."""
from argparse import ArgumentParser
from typing import NamedTuple

from orbits import sample
from penta_splice import bits
from penta_toll_eye_latch import STATES
from penta_toll_station import PACKETS
from penta_toll_swift import PERIOD
from penta_toll_swift_boot_fifo import tail
from penta_toll_swift_boot_loop import capture
from penta_toll_swift_boot_solo import Growth, follow, supply
from penta_toll_swift_ring import WARMUP, word
from rule30 import Row


DOWN = (0, 4, 0, 4)


class Countdown(NamedTuple):
    queue: Growth
    signals: str
    first: int | None


def contacts(bit, sites, turns, backend, transfer):
    """The phase q starts low. Each open turn replaces q by the pickup b."""
    if turns < 1:
        raise ValueError("expected a positive number of turns")
    east = tail(sites)
    left = capture(supply(turns, backend, DOWN), backend)
    row = Row(left+word(bit, 0)+east, 208-len(left))
    points = [(j*PERIOD, 220, 1) for j in range(turns+1)]
    points.extend((j*PERIOD, -WARMUP, WARMUP+208) for j in range(turns+1))
    points.extend((j*PERIOD, 208, 13) for j in range(turns+1))
    points.extend((j*PERIOD+WARMUP, 0, 8) for j in range(turns+1))
    points.extend((j*PERIOD+t, i, 1) for j in range(turns)
                  for t, i in ((344, 2), (345, 2), (348, 3), (349, -1), (352, -1), (400, -21)))
    assert min(i-t for t, i, _ in points) == row.start
    points.sort()
    _, data = sample(row, points, backend)
    raw = dict(zip(points, data, strict=True))
    reads = "".join(raw[j*PERIOD, 220, 1] for j in range(turns+1))
    assert reads[0] == str(int(bit))
    q = 0
    pulses = []
    signals = ""
    for j, b in enumerate(map(int, reads)):
        t = j*PERIOD
        assert raw[t, -WARMUP, WARMUP+208] == raw[0, -WARMUP, WARMUP+208]
        assert raw[t, 208, 13] == word(b, q)
        assert raw[t+WARMUP, 0, 8] == bits(PACKETS[STATES[2*q+b]], 8)
        if j < turns:
            low, high = raw[t+344, 2, 1], raw[t+345, 2, 1]
            zero = raw[t+348, 3, 1]
            assert low == str(1-b) and high == str(q*b)
            assert zero == str((1-q)*(1-b))
            assert raw[t+349, -1, 1] == raw[t+352, -1, 1] == str(b)
            late = raw[t+400, -21, 1]
            assert late == zero
            sent = ("0" if low == "1" else "") + ("1" if high == "1" else "")
            if transfer:
                sent += (zero+late).replace("0", "")
            pulses.append(sent)
            signals += zero
        q = b
    return reads, tuple(pulses), signals


def replay(n, sites, *, turns=None, backend="auto"):
    """Unary countdown with a high at site 3 to signal zero."""
    if n < 0:
        raise ValueError("expected a nonnegative counter")
    if turns is None:
        turns = (n+1)*(n+2)//2
    reads, pulses, signals = contacts(n > 0, sites, turns, backend, False)
    first = PERIOD*signals.index("1")+348 if "1" in signals else None
    return Countdown(follow(reads, pulses, "1"*n+"0"), signals, first)


def move(x, y, sites, *, turns=None, backend="auto"):
    """Transfer X to Y. Y is represented by one more high than its value."""
    if min(x, y) < 0:
        raise ValueError("expected nonnegative counters")
    seed = "1"*x+"00"+"1"*(y+1)+"0"
    if turns is None:
        turns = x*len(seed)+2
    reads, pulses, signals = contacts(x > 0, sites, turns, backend, True)
    first = PERIOD*(signals.index("11")+1)+348 if "11" in signals else None
    return Countdown(follow(reads, pulses, seed), signals, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="initial counter")
    parser.add_argument("sites", type=int, nargs="*", help="initial high sites east of 220")
    parser.add_argument("--turns", type=int, help="number of complete turns")
    parser.add_argument("--move", type=int, metavar="Y", help="transfer from the first counter to Y")
    args = parser.parse_args()
    if args.move is None:
        print(replay(args.n, args.sites, turns=args.turns))
    else:
        print(move(args.n, args.move, args.sites, turns=args.turns))
