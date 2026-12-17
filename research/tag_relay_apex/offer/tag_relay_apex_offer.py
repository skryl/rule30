"""Stationary open receiver for guarded 0110 with either or both highs."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_eye.hidden_tile_holly_apex_eye import detector
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, SPIN, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK

DISTANCE = 963
PERIOD = 11961
ARRIVAL = 11792
PORT = 82
GUARD = 84
KEY = 257579
EAST = "01100110000011011"


def accepts(w):
    """Low guard and a four-cell payload in increasing coordinate order."""
    if len(w) != 5 or set(w) - {"0", "1"}:
        raise ValueError("expected a guard and four binary data cells")
    return w[:2] == "00" and "1" in w[2:4]


def controls(target="", backend="auto"):
    y = target
    for _ in range(10):
        y = preload(y, 16, SPIN_CLOCK, backend)+word(SPIN, 23)
    x = KEY | (2 << 21)
    trace = []
    for _ in range(9):
        trace.append(x & 3)
        x ^= (x >> 1) | (x >> 2)
    return preload(y, 9, trace, backend)+word(KEY, 21)


def issue(target="", backend="auto"):
    y = controls(target, backend)
    if not y.endswith("00"):
        raise AssertionError("expected stock alignment")
    dist, date = 1736+9*DISTANCE, 1500+10*DISTANCE
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y[:-2], date, rim, backend)
    data = load(west+panel(DISTANCE), backend)
    if len(data) != len(target)+PERIOD:
        raise AssertionError("wrong turn geometry")
    return data


@lru_cache(maxsize=12)
def setup(laps, backend):
    y = issue("", backend)[-2999:]
    for _ in range(laps):
        y = issue(y, backend)
    return y


def initial(laps, east=EAST, right="0", backend="auto"):
    y = setup(laps, backend)
    return Row(y+word(PHASES[5], WIDTHS[5])+east, -len(y), right=right)


def replay(laps=4, east=EAST, right="0", *, edits=(), backend="auto"):
    """Apply optional flips after polling, then scan the actual whole column."""
    if laps < 1 or any(k not in range(laps) or j not in range(84, 89) for k, j in edits):
        raise ValueError("expected an in-range visit and sites 84 through 88")
    row = initial(laps, east, right, backend)
    points = [(k*PERIOD+ARRIVAL, PORT, 7) for k in range(laps)]
    points += [(k*PERIOD, 0, 37) for k in range(laps+1)]
    changes = [(k*PERIOD+ARRIVAL, j) for k, j in edits]
    windows = [(t, -884, 1) for t in range(laps*PERIOD+2116)]
    engine, data = sample(row, sorted(points+windows), backend, flips=changes)
    column = "".join(s for s in data if len(s) == 1)
    reports = [s for s in data if len(s) == 7]
    shells = [s for s in data if len(s) == 37]
    hits = detector(column)
    expected, latched, samples = [], False, []
    for k in range(laps+1):
        phase = 13 if latched else 5
        if not shells[k].startswith(word(PHASES[phase], WIDTHS[phase])):
            raise AssertionError(("register", k, phase))
        if latched:
            expected.append(k*PERIOD)
        if k == laps:
            break
        header, payload = reports[k][:2], reports[k][2:]
        if header != ("11" if latched else "01"):
            raise AssertionError(("header", k, header))
        observed = "".join(str(int(b) ^ (edits.count((k, j)) % 2))
                           for j, b in enumerate(payload, GUARD))
        samples.append((payload, observed))
        latched = latched or accepts(observed)
    if hits != tuple(expected):
        raise AssertionError(("unclocked starts", hits, expected))
    return engine, tuple(samples), hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--laps", type=int, default=4)
    parser.add_argument("--east", default=EAST)
    parser.add_argument("--erase", action="store_true")
    args = parser.parse_args()
    flips = ((0, 86), (0, 87)) if args.erase else ()
    if args.erase and args.east != EAST:
        parser.error("--erase uses the first genuine packet of the default eastern patch")
    label, pairs, times = replay(args.laps, args.east, edits=flips)
    for n, (actual, received) in enumerate(pairs):
        print(f"{n*PERIOD+ARRIVAL:6} guard {actual[0]}  sent {actual[1:]}  received {received[1:]}")
    print(label, "stationary matches", times)
