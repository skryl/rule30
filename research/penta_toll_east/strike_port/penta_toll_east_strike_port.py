"""One ordinary Rule 30 orbit connects an eastern pickup to the B75 Strike alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom.b75_meter.forward_loom_b75_meter import UNIT, _custom
from research.forward_loom.b75_strike.forward_loom_b75_strike import BEAT, MARK, OPS, REST, SENSOR, SPATIAL, START, expand, starts
from research.hidden_tile.holly_home.hidden_tile_holly_home import SPIN, load
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import sample
from research.penta_toll.overview.penta_toll import put
from research.penta_toll_east.overview.penta_toll_east import LOW
from research.penta_toll_east.duet.penta_toll_east_duet import opening
from research.penta_toll.station.penta_toll_station import CLOCK, PACKETS, PERIOD, bits
from research.general.rule30.rule30 import Row

COMMANDS = (89832, 13682)+(SPIN,)*5
PICKUP = (69108, 168)
CONTACT = (PERIOD+19, -8)


@lru_cache(maxsize=4)
def western(complete=False, backend="auto"):
    y = ""
    if complete:
        for op, extra in reversed(REST):
            pre, post = OPS[op]
            y = _custom(expand(pre), expand(post)+(SPIN,)*extra, 1031+6*extra, y, backend)
    y = _custom(COMMANDS, (SPIN,)*34, 1247, y, backend)
    y = opening(y, backend)
    for _ in range(3):
        y = load((CLOCK,), y, backend)
        y = put(y, 136166, 18, backend)
    y = load(LOW, y, backend)
    assert len(y) == PERIOD+(UNIT if complete else 14915)
    return y


def seed(data, *, complete=False, backend="auto"):
    """Use the 0b pairs and first high end marker of the Aria input format."""
    if set(data) - {"0", "1"}:
        raise ValueError("expected binary data")
    east = "0000"+"".join("0"+v for v in data)+"1"
    y = western(complete, backend)
    return Row(y+bits(PACKETS[1], 8)+east, -len(y))


@dataclass(frozen=True)
class Replay:
    backend: str
    pickup: int
    returned: int
    at_pin: int
    alarm: bool
    missing_high: bool
    vertical: tuple | None
    canonical: bool | None


def replay(data, *, complete=False, backend="auto", scan=False, flip=None):
    """With no flip, neither the row nor any site is edited after initialization."""
    if flip not in (None, PICKUP, CONTACT):
        raise ValueError("supported diagnostic flips are at pickup and contact")
    row = seed(data, complete=complete, backend=backend)
    t = PERIOD
    windows = [(*PICKUP, 1), (t, 0, 8), (*CONTACT, 1), (t+91, -42, 11),
               (t+MARK, START, len(SPATIAL)), (t+BEAT, SENSOR, 1)]
    if complete:
        windows.append((t+UNIT, 0, 11))
    vertical = None
    if scan:
        windows.extend((k, SENSOR, 1) for k in range(t+14915) if k != t+BEAT)
        windows.sort()
    name, raw = sample(row, windows, backend, flip=flip)
    if scan:
        column = "".join(v for (_, j, _), v in zip(windows, raw) if j == SENSOR)
        vertical = tuple(starts(column))
        raw = [v for (k, j, _), v in zip(windows, raw) if j != SENSOR or k == t+BEAT]
    first, returned, pulse, landing, mark, high = raw[:6]
    b = int(first) ^ int(flip == PICKUP)
    assert int(returned[5]) == int(pulse) == b
    fired = mark == SPATIAL
    canonical = raw[6].startswith(packet(5)) if complete else None
    if flip != CONTACT:
        assert landing.startswith(packet(0 if b else 6))
        assert fired == (high == "0") == bool(b)
        assert canonical is not False
    if scan:
        assert vertical == ((t+MARK,) if fired else ())
    return Replay(name, int(first), PACKETS.index(int(returned[::-1], 2)), int(pulse),
                  fired, high == "0", vertical, canonical)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="*", default=["0", "1"])
    parser.add_argument("--complete", action="store_true", help="verify the full first B75 return")
    parser.add_argument("--scan", action="store_true", help="scan all complete early vertical windows")
    parser.add_argument("--compare", action="store_true", help="run separate diagnostic flips")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    changes = (None, PICKUP, CONTACT) if args.compare else (None,)
    for data in args.data:
        for flip in changes:
            print(data, "flip", flip, replay(data, complete=args.complete, backend=args.backend,
                  scan=args.scan, flip=flip))
