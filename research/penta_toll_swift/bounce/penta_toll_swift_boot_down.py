"""A fixed site-3 zero test on the decrement station's unaltered Rule 30 orbit."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.penta_toll.eye_latch.penta_toll_eye_latch import STATES
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PERIOD
from research.penta_toll_swift.loop.penta_toll_swift_boot_fifo import tail
from research.penta_toll_swift.loop.penta_toll_swift_boot_loop import capture
from research.penta_toll_swift.solo.penta_toll_swift_boot_solo import Growth, follow, supply
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP, word
from research.general.rule30.rule30 import Row


DOWN = (0, 4, 0, 4)
BOUNCE = (4, 4, 0, 4)
REFLECT = (4, 4, 4, 0)


class Countdown(NamedTuple):
    queue: Growth
    signals: str
    first: int | None


class Reversal(NamedTuple):
    queue: Growth
    signals: str
    confirmed: tuple


class Reflection(NamedTuple):
    raw: str
    queue: Growth
    signals: str
    confirmed: tuple


def short_gaps(raw, turns, shift):
    """Read only the site-3 contact times. Keep the end of each 69,535-tick gap."""
    highs = [j*PERIOD+shift+delta for j in range(turns) for delta in (1, 3)
             if raw[j*PERIOD+shift+delta, 3, 1] == "1"]
    return tuple(b for a, b in zip(highs, highs[1:]) if b-a == PERIOD-2)


def contacts(bit, sites, turns, backend, transfer, *, bounce=False, invert=False):
    """The phase starts low. Update by b or, for a two-turn reversal, by ¬q OR b."""
    if turns < 1:
        raise ValueError("expected a positive number of turns")
    east = tail(sites)
    if invert and not bounce:
        raise ValueError("the complemented installation requires the two-turn restart")
    destination = REFLECT if invert else BOUNCE if bounce else DOWN
    left = capture(supply(turns, backend, destination), backend)
    row = Row(left+word(bit, 0)+east, 208-len(left))
    points = [(j*PERIOD, 220, 1) for j in range(turns+1)]
    points.extend((j*PERIOD, -WARMUP, WARMUP+208) for j in range(turns+1))
    points.extend((j*PERIOD, 208, 13) for j in range(turns+1))
    points.extend((j*PERIOD+WARMUP, 0, 8) for j in range(turns+1))
    points.extend((j*PERIOD+t, i, 1) for j in range(turns)
                  for t, i in ((344, 2), (345, 2), (348, 3), (349, -1), (352, -1), (400, -21)))
    if invert:
        points.extend((j*PERIOD+t, i, 1) for j in range(turns)
                      for t, i in ((345, 3), (347, 4), (347, 3)))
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
            if invert:
                low, high = raw[t+345, 3, 1], raw[t+347, 4, 1]
                zero = raw[t+347, 3, 1]
                assert low == str(b) and high == str(q*(1-b)) and zero == str((1-q)*b)
            sent = ("0" if low == "1" else "") + ("1" if high == "1" else "")
            if bounce:
                sent += zero.replace("0", "")
            elif transfer:
                sent += (zero+late).replace("0", "")
            pulses.append(sent)
            signals += zero
        q = int(not q or (b ^ invert)) if bounce else b
    if invert:
        assert short_gaps(raw, turns, WARMUP) == tuple(
            PERIOD*(j+1)+345 for j in range(turns-1)
            if signals[j] == reads[j+1] == "1")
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


def bounce(x, y, sites, *, turns=9, backend="auto"):
    """At zero two lows send 010, replacing W(0,Y) by W(Y+1,0)."""
    if min(x, y) < 0:
        raise ValueError("expected nonnegative counters")
    seed = "1"*x+"00"+"1"*(y+1)+"0"
    reads, pulses, zeros = contacts(x > 0, sites, turns, backend, False, bounce=True)
    reports = tuple(PERIOD*(j+1)+344 for j in range(turns-1)
                    if zeros[j] == "1" and reads[j+1] == "0")
    return Reversal(follow(reads, pulses, seed), zeros, reports)


def reflect(x, y, sites, *, turns=9, backend="auto"):
    """Complement the pickup once at the station. Both report contacts are now site 3."""
    if min(x, y) < 0:
        raise ValueError("expected nonnegative counters")
    seed = "1"*x+"00"+"1"*(y+1)+"0"
    raw, pulses, zeros = contacts(x == 0, sites, turns, backend, False, bounce=True, invert=True)
    reports = tuple(PERIOD*(j+1)+345 for j in range(turns-1)
                    if zeros[j] == "1" and raw[j+1] == "1")
    reads = raw.translate(str.maketrans("01", "10"))
    return Reflection(raw, follow(reads, pulses, seed), zeros, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="initial counter")
    parser.add_argument("sites", type=int, nargs="*", help="initial high sites east of 220")
    parser.add_argument("--turns", type=int, help="number of complete turns")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--move", type=int, metavar="Y", help="transfer from the first counter to Y")
    mode.add_argument("--bounce", type=int, metavar="Y", help="two-turn restart after a transfer")
    mode.add_argument("--reflect", type=int, metavar="Y", help="restart with complemented pickup")
    args = parser.parse_args()
    if args.reflect is not None:
        turns = 9 if args.turns is None else args.turns
        print(reflect(args.n, args.reflect, args.sites, turns=turns))
    elif args.bounce is not None:
        turns = 9 if args.turns is None else args.turns
        print(bounce(args.n, args.bounce, args.sites, turns=turns))
    elif args.move is None:
        print(replay(args.n, args.sites, turns=args.turns))
    else:
        print(move(args.n, args.move, args.sites, turns=args.turns))
