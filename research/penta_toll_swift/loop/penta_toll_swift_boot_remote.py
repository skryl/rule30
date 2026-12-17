"""Two stationary pickups, a western lamp and a phase-sensitive alarm."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import bits
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE, PROBES, SENSOR
from research.penta_toll.station.penta_toll_station import PACKETS
from research.penta_toll_swift.overview.penta_toll_swift import PAIR, STATES, halfway, turn
from research.penta_toll_swift.boot.penta_toll_swift_boot import COLD, GROUP, LENGTH, launch, lead, western, windows
from research.general.rule30.rule30 import Row, binary

PROGRAM = COLD + (("oneLow", True, True), *COLD[1:])
MENU = (0, None, None)
WHEN = 2*GROUP+ANCHOR


def tail(sites):
    """An otherwise blank eastern input, beginning at site 8."""
    if any(i < 8 for i in sites):
        raise ValueError("only the east from site 8 onward is writable")
    east = bytearray(b"0"*(max(sites, default=7)-7))
    for i in sites:
        east[i-8] = 49
    return east.decode()


@lru_cache(maxsize=4)
def prepare(groups, alarm, backend):
    if groups not in (1, 2) or (alarm and groups != 2):
        raise ValueError("one or two groups, with the alarm after the second")
    # One additional Toll turn covers the complete cone of the plate
    # and the 39 taps at WHEN, including their westernmost point.
    extra = turn("", PAIR["stop"][0], halfway("stop"), False, backend) if alarm else ""
    left = western(PROGRAM[:3*groups], MENU[:groups+1], backend, extra)
    packet = bits(PACKETS[lead(0, COLD[0], MENU)[1][0]], 8)
    assert len(left) == groups*GROUP+alarm*PERIOD
    return left, packet


class Result(NamedTuple):
    east: str
    received: str
    register: str
    lamps: str
    alarm: int | None


def replay(sites=(), *, groups=2, alarm=True, flip=None, backend="auto"):
    """Simulate one exact orbit. An optional contact flip is diagnostic only."""
    return replay_word(tail(tuple(sites)), groups=groups, alarm=alarm, flip=flip, backend=backend)


def replay_word(east, *, groups=2, alarm=True, flip=None, backend="auto"):
    binary(east)
    if flip is not None and flip not in range(1, groups+1):
        raise ValueError("expected the number of a live pickup")
    left, packet = prepare(groups, alarm, backend)
    row = Row(left+packet+east, -len(left))
    points = [(GROUP*g+t, i, n) for g in range(groups) for t, i, n in windows()]
    points += [(j*LENGTH, 4, 1) for j in range(3*groups+1)]
    if alarm:
        points += [(WHEN, PLATE, len(SPATIAL))]
        points += [(WHEN+d, SENSOR, 1) for d in PROBES]
    points.sort()
    assert min(i-t for t, i, _ in points) >= row.start
    edit = None if flip is None else (flip*GROUP-344, 220)
    _, data = sample(row, points, backend, flip=edit)
    raw = dict(zip(points, data, strict=True))

    register = "".join(raw[j*LENGTH, 4, 1] for j in range(3*groups+1))
    lamps = pickups = received = ""
    for g in range(groups):
        start = g*GROUP
        lamps += "".join(raw[start+t, i, n] for t, i, n in windows()[:9])
        value = raw[start+GROUP-344, 220, 1]
        pickups += value
        received += str(int(value) ^ (flip == g+1))
        q = int(received[0]) if g else 0
        assert raw[start+GROUP, 0, 8] == bits(PACKETS[STATES[2*q+int(received[g])]], 8)
    assert register == "000"+"".join(b*3 for b in received[:-1])+received[-1]
    assert lamps == ("0"*9 if groups == 1 else "0"*11+received[0]+"0"*6)
    hit = None
    if alarm:
        fires = raw[WHEN, PLATE, len(SPATIAL)] == SPATIAL
        detects = all(raw[WHEN+d, SENSOR, 1] == VERTICAL[d] for d in PROBES)
        assert fires == detects == (received == "01")
        if fires:
            hit = WHEN
    return Result(pickups, received, register, lamps, hit)


def follow(bit, *, open_start=False, packet_only=False, east="", backend="auto"):
    """Observe both pickups and the retransmitted bit on a restarted orbit."""
    _, _, patch = launch(bit, backend=backend, open_start=open_start,
                         packet_only=packet_only, tail=east)
    assert patch[:8] == prepare(2, True, backend)[1]
    return replay_word(patch[8:], backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sites", nargs="*", type=int, help="initial high sites in blank east")
    parser.add_argument("--first", action="store_true", help="stop after the first pickup")
    parser.add_argument("--flip", type=int, help="diagnostic contact inversion (1 or 2)")
    args = parser.parse_args()
    print(replay(args.sites, groups=1 if args.first else 2, alarm=not args.first, flip=args.flip))
