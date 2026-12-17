"""Stationary three-bit Rule 30 receiver with a permanent alarm latch."""

from argparse import ArgumentParser
from functools import lru_cache
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK

DISTANCE = 995
PERIOD = 12337
ARRIVAL = 12112
PORT = 114
KEY = 14173
SENSOR = -884
HIGHS = (19, 424, 515, 617, 1006, 1309, 1612, 1915)
MISSING = 2115


def controls(target, backend):
    y = target
    for _ in range(14):
        y = preload(y, 16, SPIN_CLOCK, backend)+word(SPIN, 23)
    return preload(y, 1, (KEY & 3,), backend)+word(KEY, 17)


def certificates():
    """Regenerate all sixteen proof paths for the 225-tick landing."""
    face = controls("", "python")
    patch = z = int(face[::-1], 2)
    edges = []
    for _ in range(225):
        edges.append(z & 3)
        z ^= (z >> 1) | (z >> 2)
    for raw in range(2, 32, 4):
        for v in (raw, raw+1):
            out, width, cert = _certificate(patch | (v << 339), 344, edges)
            phase = 13 if v & 1 or v & 4 and v & 24 else 5
            if width < WIDTHS[phase] or out & ((1 << WIDTHS[phase])-1) != PHASES[phase]:
                raise AssertionError(("landing", v, width, out))
            yield v, cert


def issue(target, backend):
    y = controls(target, backend)
    if not y.endswith("00"):
        raise AssertionError("stock alignment")
    dist, date = 1736+9*DISTANCE, 1500+10*DISTANCE
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y[:-2], date, rim, backend)
    data = load(west+panel(DISTANCE), backend)
    if len(data) != len(target)+PERIOD:
        raise AssertionError("turn geometry")
    return data


@lru_cache(maxsize=4)
def setup(laps, backend):
    """All western cells needed for the last 2115-tick sensor cone."""
    y = issue("", backend)[-(MISSING-SENSOR):]
    for _ in range(laps):
        y = issue(y, backend)
    return y


def initial(laps, east="", right="0", backend="auto"):
    y = setup(laps, backend)
    return Row(y+word(PHASES[5], WIDTHS[5])+east, -len(y), right=right)


def detector(column):
    """The only input is the sensor column. Check every possible complete start."""
    return tuple(t for t in range(len(column)-MISSING)
                 if column[t+MISSING] == "0" and all(column[t+j] == "1" for j in HIGHS))


def replay(laps=5, east="", right="0", *, flips=(), backend="auto"):
    if laps < 1 or any(k not in range(laps) or j not in range(116, 119) for k, j in flips):
        raise ValueError("expected positive laps and flips at arrivals, sites 116..118")
    row = initial(laps, east, right, backend)
    points = [(k*PERIOD+ARRIVAL, PORT, 5) for k in range(laps)]
    points += [(k*PERIOD, 0, 37) for k in range(laps+1)]
    changes = [(k*PERIOD+ARRIVAL, j) for k, j in flips]
    windows = [(t, SENSOR, 1) for t in range(laps*PERIOD+MISSING+1)]
    engine, data = sample(row, sorted(points+windows), backend, flips=changes)
    column = "".join(s for s in data if len(s) == 1)
    reports = [s for s in data if len(s) == 5]
    shells = [s for s in data if len(s) == 37]
    hits = detector(column)
    expected, locked, samples = [], False, []
    for k in range(laps+1):
        phase = 13 if locked else 5
        if not shells[k].startswith(word(PHASES[phase], WIDTHS[phase])):
            raise AssertionError(("register", k, phase))
        if (column[k*PERIOD+MISSING] == "0") != locked:
            raise AssertionError(("heartbeat", k))
        if locked:
            expected.append(k*PERIOD)
        if k == laps:
            break
        header, triple = reports[k][:2], reports[k][2:]
        if header != ("11" if locked else "01") or (locked and triple != "101"):
            raise AssertionError(("arrival", k, reports[k]))
        edited = "".join(str(int(b) ^ (changes.count((k*PERIOD+ARRIVAL, j)) % 2))
                         for j, b in enumerate(triple, 116))
        samples.append(edited)
        locked = locked or (edited[0] == "1" and "1" in edited[1:])
    if hits != tuple(expected):
        raise AssertionError(("unclocked starts", hits, expected))
    return engine, samples, hits


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--laps", type=int, default=5)
    cli.add_argument("--east", default="1001")
    cli.add_argument("--right", default="0")
    cli.add_argument("--flip", nargs=2, type=int, action="append", default=[])
    args = cli.parse_args()
    engine, samples, hits = replay(args.laps, args.east, args.right, flips=args.flip)
    print(engine, "arrival triples", *samples)
    print("alarm starts", *hits)
