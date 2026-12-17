"""A stationary site-220 pickup and a two-lamp header every 69,537 Rule 30 ticks."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.penta_toll.eye_latch.penta_toll_eye_latch import STATES
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PERIOD, outgoing, turn
from research.penta_toll_swift.loop.penta_toll_swift_boot_fifo import tail
from research.penta_toll_swift.loop.penta_toll_swift_boot_loop import capture
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP, word
from research.general.rule30.rule30 import Row, binary


DEFAULT = outgoing(False)
DIRECT = (0, 0, 3, 1)
COMMON = (221, 222, 223, 225, 228, 229, 230, 231)
INVERTED = (221, 222, 223, 227, 230, 231, 234, 236, 238, 239, 240, 241, 244)


@lru_cache(maxsize=12)
def supply(turns, backend, dest=DEFAULT):
    """A cumulative western prefix of identical open turns."""
    if turns == 0:
        return ""
    return turn(supply(turns-1, backend, dest), "burst", dest, True, backend)


class Result(NamedTuple):
    pickups: str
    sent: str
    matched: int


class Timed(NamedTuple):
    pickups: str
    register: str
    lamps: str
    matched: int


class Growth(NamedTuple):
    pickups: str
    sent: tuple
    processed: int
    pending: str


def follow(reads, pulses, seed):
    """Check the queue after the orbit has run. Nothing here drives a pickup."""
    pending = seed
    processed = 0
    for received, emitted in zip(reads[:-1], pulses, strict=True):
        if pending[0] != received:
            break
        pending = pending[1:] + emitted
        processed += 1
    return Growth(reads, pulses, processed, pending)


def replay(bit, east="", *, turns=10, backend="auto", timed=False, dest=DEFAULT, depth=2,
           seed=None, twin=False):
    """Count successful returns on the actual receiver. Depth only selects comparisons."""
    if turns < 1 or bit not in (0, 1):
        raise ValueError("expected a bit and a positive number of turns")
    if depth < 1:
        raise ValueError("expected a positive depth")
    if twin and seed is None:
        raise ValueError("expected a two-counter seed")
    if seed is not None:
        if timed or not seed:
            raise ValueError("the growing queue needs a nonempty seed and unshifted pulses")
        binary(seed)
    binary(east)
    if len(dest) != 4 or dest[:2] != (0, 0) or any(i not in range(5) for i in dest):
        raise ValueError("expected the two open destinations followed by two dormant entries")
    left = capture(supply(turns, backend, dest), backend)
    row = Row(left+word(bit, 0)+east, 208-len(left))
    points = [(j*PERIOD, 220, 1) for j in range(turns+1)]
    points.extend((j*PERIOD, -WARMUP, WARMUP+220) for j in range(turns+1))
    points.extend((WARMUP+j*PERIOD, 0, 8) for j in range(turns+1))
    points.extend((t+j*PERIOD, -1, 1) for j in range(turns) for t in (349, 352))
    points.extend((j*PERIOD+t, i, 1) for j in range(turns)
                  for t, i in ((344, 4), (345, 4), (346, 4), (353, -3), (354, -3)))
    assert min(i-t for t, i, _ in points) == row.start
    points.sort()
    _, values = sample(row, points, backend)
    raw = dict(zip(points, values, strict=True))
    reads = "".join(raw[j*PERIOD, 220, 1] for j in range(turns+1))
    assert reads[0] == str(bit)
    sent = ""
    pulses = []
    for j, b in enumerate(reads):
        assert raw[j*PERIOD, -WARMUP, WARMUP+220] == raw[0, -WARMUP, WARMUP+220]
        assert raw[WARMUP+j*PERIOD, 0, 8] == bits(PACKETS[STATES[int(b)]], 8)
        if j < turns:
            a = raw[349+j*PERIOD, -1, 1]
            assert a == raw[352+j*PERIOD, -1, 1] == b
            sent += a
            t0 = j*PERIOD
            for delta in (0, 1):
                assert raw[t0+344+delta, 4, 1] == raw[t0+353+delta, -3, 1] == str(int(b) ^ delta)
            assert raw[t0+346, 4, 1] == raw[t0+345, 4, 1]
            if twin:
                first = raw[t0+344, 4, 1]
                extra = raw[t0+345, 4, 1] + raw[t0+346, 4, 1]
            else:
                first = raw[t0+353, -3, 1]
                extra = raw[t0+354, -3, 1]
            pulses.append(first + extra.replace("0", ""))
    if seed is not None:
        return follow(reads, tuple(pulses), seed)
    if timed:
        register = lamps = ""
        for j in range(turns):
            t0 = j*PERIOD
            late = int(j % 4 == 3)
            register += raw[t0+344+late, 4, 1]
            lamps += raw[t0+353+late, -3, 1]
        matched = next((j for j, b in enumerate(register[depth:]) if b != lamps[j]),
                       max(turns-depth, 0))
        return Timed(reads, register, lamps, matched)
    matched = next((j for j, b in enumerate(reads[depth:]) if b != sent[j]),
                   max(turns+1-depth, 0))
    return Result(reads, sent, matched)


def direct(a, b, *, turns=4, backend="auto", inverted=False):
    """Two independent bits at 220 and 237. Also check the older inverted encoding."""
    if b not in (0, 1):
        raise ValueError("expected two bits")
    if inverted:
        east = tail(INVERTED if b else (*INVERTED, 233))
    else:
        east = tail((*COMMON, 237) if b else COMMON)
    return replay(a, east, turns=turns, backend=backend, dest=DIRECT)


def select(a, b, c, *, insert=True, turns=5, backend="auto"):
    """Place the new marker at 25680 to insert or at 25440 to merge."""
    if b not in (0, 1) or c not in (0, 1):
        raise ValueError("expected three bits")
    sites = (*COMMON, 237) if b else COMMON
    if c:
        sites = (*sites, 25680 if insert else 25440)
    depth = 3 if insert and b and c else 2
    return replay(a, tail(sites), turns=turns, backend=backend, dest=DIRECT, depth=depth)


def unary(a, b, c, *, turns=6, backend="auto"):
    """Two independent markers change the initial length to 1+B+C."""
    if b not in (0, 1) or c not in (0, 1):
        raise ValueError("expected three bits")
    sites = [221, 228] + ([233] if b else []) + ([267] if c else [])
    return replay(a, tail(sites), turns=turns, backend=backend, dest=DIRECT, depth=1+b+c)


def grow(a, sites, *, count=0, turns=10, backend="auto"):
    """A zero at the head increments the unary count. A one is a comparison row."""
    if count < 0:
        raise ValueError("expected a nonnegative initial count")
    return replay(a, tail(sites), turns=turns, backend=backend, dest=DIRECT,
                  seed=str(int(a))+"1"*count)


def twin(x, y, sites, *, turns=10, backend="auto"):
    """Two adjacent unary fields and three actual register contacts per turn."""
    if min(x, y) < 0:
        raise ValueError("expected nonnegative initial counts")
    return replay(0, tail(sites), turns=turns, backend=backend, dest=DIRECT, twin=True,
                  seed="0"+"1"*x+"0"+"1"*y)


def pair(a, b, *, turns=6, backend="auto"):
    """The second bit chooses two equal markers independently of site 220."""
    if b not in (0, 1):
        raise ValueError("expected two bits")
    sites = [223, 227] if b else [221, 223, 224, 227]
    return replay(a, tail(sites), turns=turns, timed=True, backend=backend)


def survivors(size, turns=8, backend="auto"):
    """A common second bit, then the ordered returns, for both initial operands."""
    if size < 0 or turns < 2:
        raise ValueError("expected a nonnegative tail size and at least two turns")
    live = list(range(1 << size))
    for n in range(2, turns+1):
        found = {"0": [], "1": []}
        for mask in live:
            east = bits(mask, size)[:size]
            low = replay(0, east, turns=n, backend=backend)
            if low.matched != n-1:
                continue
            high = replay(1, east, turns=n, backend=backend)
            if high.matched == n-1 and low.pickups[1] == high.pickups[1]:
                found[low.pickups[1]].append(mask)
        yield n-1, found
        live = sorted(found["0"]+found["1"])
        if not live:
            break


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sites", type=int, nargs="*", help="common high sites east of 220")
    parser.add_argument("--turns", type=int, default=10)
    parser.add_argument("--scan", type=int, help="scan all tails of this width, bit 0 at 221")
    parser.add_argument("--timed", action="store_true", help="check fixed sites 4 and -3")
    parser.add_argument("--direct", action="store_true", help="show all four direct input words")
    parser.add_argument("--inverted", action="store_true", help="use inverted B at site 233")
    parser.add_argument("--marks", action="store_true", help="show the two three-cell layouts")
    parser.add_argument("--unary", action="store_true", help="rotate a unary word")
    parser.add_argument("--grow", type=int, help="start with this unary count")
    parser.add_argument("--twin", type=int, nargs=2, help="start with these two unary counts")
    parser.add_argument("--pair", action="store_true", help="show all four timed input words")
    args = parser.parse_args()
    if args.scan is not None:
        for count, words in survivors(args.scan, args.turns):
            print(count, words, flush=True)
    elif args.twin is not None:
        print(twin(*args.twin, args.sites, turns=args.turns), flush=True)
    elif args.grow is not None:
        for a in range(2):
            print(a, grow(a, args.sites, count=args.grow, turns=args.turns), flush=True)
    elif args.unary:
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    print(a, b, c, unary(a, b, c, turns=args.turns), flush=True)
    elif args.marks:
        for insert in (False, True):
            for a in range(2):
                for b in range(2):
                    for c in range(2):
                        print("insert" if insert else "merge", a, b, c,
                              select(a, b, c, insert=insert, turns=args.turns), flush=True)
    elif args.direct or args.inverted:
        for a in range(2):
            for b in range(2):
                print(a, b, direct(a, b, turns=args.turns, inverted=args.inverted), flush=True)
    elif args.pair:
        for a in range(2):
            for b in range(2):
                print(a, b, pair(a, b, turns=args.turns), flush=True)
    else:
        for b in range(2):
            print(replay(b, tail(args.sites), turns=args.turns, timed=args.timed), flush=True)
