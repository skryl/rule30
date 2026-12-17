"""A single isolated site 220, a protected reset and a later site-220 pickup."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta_toll.overview.penta_toll import PERIOD, PLATE, PROBES, SENSOR
from research.penta_toll.eye_latch.penta_toll_eye_latch import EDGES, STATES
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PAIR, halfway, turn
from research.penta_toll_swift.boot.penta_toll_swift_boot import COLD, GROUP, LENGTH, prefix, western, windows
from research.penta_toll_swift.loop.penta_toll_swift_boot_remote import MENU, PROGRAM, WHEN
from research.penta_toll_swift.ring.penta_toll_swift_ring import PREFIX, WARMUP, word
from research.general.rule30.rule30 import Row, binary

# Starts immediately after the single input site 220.
COMMON = "000001"
RESET = WARMUP+GROUP
ALARM = RESET+WHEN


@lru_cache(maxsize=4)
def west(full, backend):
    """Construct the initial interval ending at site 207, inclusive."""
    program = prefix("triple") + (PROGRAM if full else COLD)
    menu = (None, *MENU) if full else (None, 0, None)
    extra = turn("", PAIR["stop"][0], halfway("stop"), False, backend) if full else ""
    y = western(program, menu, backend, extra)
    assert len(y) == LENGTH*len(program)+full*PERIOD
    return capture(y, backend)


@lru_cache(maxsize=4)
def capture(y, backend):
    target = load((212580,) + (CLOCK,)*14, y, backend)
    edge = tuple((EDGES >> (2*i)) & 3 for i in range(87, 236))
    left = preload(target, 149, edge, backend)
    assert len(left)+59 == WARMUP+len(y)
    return left + bits(PREFIX % (1 << 267), 267)


def install(bit, tail=COMMON, *, full=False, backend="auto"):
    binary(tail)
    packet = word(bit, 0)
    left = west(full, backend)
    return Row(left+packet+tail, 208-len(left))


class Result(NamedTuple):
    input: int
    pickups: str
    register: str
    lamps: str
    alarm: int | None


def replay(bit, tail=COMMON, *, full=False, backend="auto"):
    """All checks refer to a single unmodified orbit from the initial bit."""
    row = install(bit, tail, full=full, backend=backend)
    groups = 3 if full else 2
    points = [(0, 220, 1), (WARMUP, 0, 8)]
    points += [(WARMUP+j*LENGTH, 4, 1) for j in range(3*groups+1)]
    points += [(WARMUP+g*GROUP+t, i, n) for g in range(groups) for t, i, n in windows()]
    if full:
        points += [(ALARM, PLATE, len(SPATIAL))]
        points += [(ALARM+d, SENSOR, 1) for d in PROBES]
    assert min(i-t for t, i, _ in points) >= row.start
    points.sort()
    _, data = sample(row, points, backend)
    raw = dict(zip(points, data, strict=True))
    assert raw[0, 220, 1] == str(bit)
    assert raw[WARMUP, 0, 8] == bits(PACKETS[STATES[bit]], 8)
    assert raw[RESET, 0, 8] == bits(PACKETS[0], 8)
    pickups = "".join(raw[g*GROUP, 220, 1] for g in range(2, groups+1))
    register = "".join(raw[WARMUP+j*LENGTH, 4, 1] for j in range(3*groups+1))
    lamps = "".join(raw[WARMUP+g*GROUP+t, i, n] for g in range(groups)
                    for t, i, n in windows()[:9])
    a = pickups[0]
    assert raw[WARMUP+2*GROUP, 0, 8] == bits(PACKETS[STATES[int(a)]], 8)
    assert register == str(bit)*3+"000"+(a*3+pickups[1] if full else a)
    assert lamps == str(bit)*3+"0"*15+("00"+a+"0"*6 if full else "")
    hit = None
    if full:
        state = STATES[2*int(a)+int(pickups[1])]
        assert raw[WARMUP+3*GROUP, 0, 8] == bits(PACKETS[state], 8)
        fires = raw[ALARM, PLATE, len(SPATIAL)] == SPATIAL
        sparse = all(raw[ALARM+d, SENSOR, 1] == VERTICAL[d] for d in PROBES)
        assert fires == sparse == (pickups == "01")
        if fires:
            hit = ALARM
    return Result(bit, pickups, register, lamps, hit)


def cycles(bit, tail=COMMON, *, count=2, backend="auto"):
    """Alternate emitting and reset groups, with the same menu on every cycle."""
    if count < 1:
        raise ValueError("expected a positive cycle count")
    binary(tail)
    program = (prefix("triple")+COLD)*count
    menu = (None, 0)*count+(None,)
    left = capture(western(program, menu, backend), backend)
    row = Row(left+word(bit, 0)+tail, 208-len(left))
    points = [(0, 220, 1)]
    points += [(WARMUP+j*LENGTH, 4, 1) for j in range(6*count+1)]
    points += [(WARMUP+g*GROUP+t, i, n) for g in range(2*count) for t, i, n in windows()]
    points.sort()
    _, data = sample(row, points, backend)
    raw = dict(zip(points, data, strict=True))
    reads = "".join(raw[2*g*GROUP, 220, 1] for g in range(count+1))
    assert reads[0] == str(bit)
    for g, b in enumerate(reads[:-1]):
        start = WARMUP+2*g*GROUP
        assert "".join(raw[start+j*LENGTH, 4, 1] for j in range(6)) == b*3+"000"
        lamps = "".join(raw[start+k*GROUP+t, i, n] for k in range(2)
                        for t, i, n in windows()[:9])
        assert lamps == b*3+"0"*15
    assert raw[WARMUP+2*count*GROUP, 4, 1] == reads[-1]
    return reads


def survivors(size, count=2, backend="auto"):
    """All low-input survivors through each cycle, mask bit 0 at site 221."""
    if size < 0 or count < 1:
        raise ValueError("expected a nonnegative tail size and positive count")
    live = list(range(1 << size))
    for k in range(1, count+1):
        live = [m for m in live
                if cycles(0, bits(m, size)[:size], count=k, backend=backend) == "0"*(k+1)]
        yield k, live


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="also verify retransmission, a second pickup and the alarm")
    parser.add_argument("--cycles", type=int,
                        help="repeat the six slots and print site 220 at each cycle boundary")
    parser.add_argument("--tail", default=COMMON, help="common right word beginning at 221")
    parser.add_argument("--scan", type=int, help="scan every low-input tail of this size")
    args = parser.parse_args()
    if args.scan is not None:
        count = 2 if args.cycles is None else args.cycles
        for k, live in survivors(args.scan, count):
            print(k, live, flush=True)
        raise SystemExit
    for b in range(2):
        if args.cycles is not None:
            print(cycles(b, args.tail, count=args.cycles), flush=True)
        else:
            print(replay(b, args.tail, full=args.full), flush=True)
