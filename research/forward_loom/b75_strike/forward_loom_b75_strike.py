"""Replay the single-site mod-seven gap alarm with raw pulse interventions."""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom.b75_meter.forward_loom_b75_meter import UNIT, _custom
from research.hidden_tile.holly.hidden_tile_holly import SPIN
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import OPS, expand, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PHASES = (0, 5, 8, 1, 6, 3, 2)
CORE = (SPIN, 316331) + (SPIN,)*5
REST = ((1, 36),)*29 + ((4, 36), (0, 45), (6, 45), (1, 45), (1, 40))
PIN = -8
SENSOR = -881
START = -4976
MARK = 978
BEAT = MARK+486
WIDTH = len(SPATIAL)


@lru_cache(maxsize=8)
def _first(future, backend):
    return _custom(CORE, (SPIN,)*34, 1247, future, backend)


@lru_cache(maxsize=3)
def tape(count, backend="auto"):
    if not isinstance(count, int) or count <= 0:
        raise ValueError("expected a positive number of intervals")
    y = ""
    for _ in range(count):
        for k, extra in reversed(REST):
            pre, post = OPS[k]
            y = _custom(expand(pre), expand(post)+(SPIN,)*extra, 1031+6*extra,
                        y, backend)
        y = _first(y, backend)
    if len(y) != UNIT*count:
        raise AssertionError("wrong tape length")
    return y


def replay(events="1", *, start=0, backend="auto", right="0", short=False, scan=False):
    if not events or set(events) - {"0", "1"}:
        raise ValueError("supply 0s or 1s")
    if start not in range(7):
        raise ValueError("start must be between 0 and 6")
    if short and len(events) != 1:
        raise ValueError("short mode accepts a single interval")
    y = _first("", backend) if short else tape(len(events), backend)
    row = Row(y+packet(PHASES[start]), -len(y), right=right)
    points, edits, slots = [], [], []
    slot = start
    for k, event in enumerate(events):
        t = k*UNIT
        slots.append(slot)
        points.extend([(t, 0, 11), (t+19, PIN, 1), (t+MARK, START, WIDTH),
                       (t+BEAT, SENSOR, 1)])
        if event == "1":
            edits.append((t+19, PIN))
        slot = 1 if event == "1" else (slot+1) % 7
    if not short:
        points.append((UNIT*len(events), 0, 11))
    if scan:
        points.extend((t, SENSOR, 1) for t in range(len(y)+SENSOR+1)
                      if t % UNIT != BEAT)
        points.sort(key=lambda p: p[0])
    name, raw = sample(row, points, backend, flips=edits)
    if scan:
        column = "".join(v for (_, j, _), v in zip(points, raw) if j == SENSOR)
        raw = [v for (t, j, _), v in zip(points, raw) if j != SENSOR or t % UNIT == BEAT]
    fires = []
    for k, (event, m) in enumerate(zip(events, slots)):
        stored, pin, pattern, level = raw[4*k:4*k+4]
        good = event == "1" and m in (0, 1, 2, 4)
        if not stored.startswith(packet(PHASES[m])) or pin != "0":
            raise AssertionError((k, stored, pin))
        if (pattern == SPATIAL) != good or (level == "0") != good:
            raise AssertionError((k, event, m, level, pattern == SPATIAL))
        if pattern == SPATIAL:
            fires.append(k*UNIT+MARK)
    if not short and not raw[-1].startswith(packet(PHASES[slot])):
        raise AssertionError((raw[-1], slot))
    if scan and tuple(starts(column)) != tuple(fires):
        raise AssertionError((tuple(starts(column)), fires))
    return name, tuple(fires)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("events", nargs="?", default="1")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    engine, reports = replay(args.events, start=args.start, short=args.short, scan=args.scan)
    print(engine, "alarm dates", reports)
