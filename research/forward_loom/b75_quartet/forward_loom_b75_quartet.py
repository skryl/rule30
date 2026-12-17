"""Replay the stationary, high-only four-pulse detector on a finite cone."""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom.b75_meter.forward_loom_b75_meter import UNIT, _custom
from research.forward_loom.b75_strike.forward_loom_b75_strike import BEAT, MARK, PIN, SENSOR, START
from research.hidden_tile.holly.hidden_tile_holly import SPIN
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import OPS, expand, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_chime.overview.track_chime import delay

PACKET = (5, 6, 8, 1)
CODES = (
    "0172367606231111111111111111007350",
    "7046061275111111111111111111111111",
    "7046646275111111111111111111111111",
    "4471757463111111111111111111111111",
)


def alignment(word):
    """Constant offset in Rule 30 ticks to align high Walker dates."""
    return UNIT*((32*delay(word)) % 35)


def kind(slot):
    return {6: 1, 26: 2, 23: 3}.get((UNIT*slot) % 35, 0)


def update(m, mode, pulse):
    if not pulse:
        return m, False
    if mode == 3:
        return (2 if m in (1, 3) else 0), m == 3
    if mode == 2:
        return (3 if m == 2 else 1), False
    return int(mode == 1), False


def _first(mode, future, backend):
    pre = (SPIN, 316512)+(SPIN,)*(5 if mode == 3 else 4)
    return _custom(pre, (SPIN,)*(41-len(pre)), 1247, future, backend)


@lru_cache(maxsize=6)
def tape(modes, backend="auto", short=False):
    """Compile western controls. Pulse positions and machine state never enter."""
    if not modes or any(m not in range(4) for m in modes):
        raise ValueError("use a nonempty sequence of modes from 0 through 3")
    if short:
        if len(modes) != 1:
            raise ValueError("short mode accepts just one interval")
        return _first(modes[0], "", backend)
    y = ""
    for mode in reversed(modes):
        for j in reversed(range(34)):
            extra = 36 if j < 30 else 45 if j < 33 else 40
            pre, post = OPS[int(CODES[mode][j])]
            y = _custom(expand(pre), expand(post)+(SPIN,)*extra, 1031+6*extra,
                        y, backend)
        y = _first(mode, y, backend)
    if len(y) != UNIT*len(modes):
        raise AssertionError("wrong tape length")
    return y


def replay(events="1", *, start=0, slot=0, backend="auto", right="0",
           short=False, scan=False):
    """One raw orbit. Each 1 raises only cell -8, once, at offset 19."""
    if not events or set(events) - {"0", "1"}:
        raise ValueError("expected a nonempty binary string")
    if start not in range(4) or slot < 0:
        raise ValueError("start must be between 0 and 3 and slot nonnegative")
    modes = tuple(kind(slot+i) for i in range(len(events)))
    y = tape(modes, backend, short)
    row = Row(y+packet(PACKET[start]), -len(y), right=right)
    points, edits, states, marks = [], [], [start], []
    for i, (mode, event) in enumerate(zip(modes, events)):
        t = i*UNIT
        points.extend([(t, 0, 11), (t+19, PIN, 1), (t+MARK, START, len(SPATIAL)),
                       (t+BEAT, SENSOR, 1)])
        if event == "1":
            edits.append((t+19, PIN))
        m, active = update(states[-1], mode, event == "1")
        states.append(m)
        marks.append(active)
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
    fired = []
    for k, yes in enumerate(marks):
        stored, value, pattern, level = raw[4*k:4*k+4]
        if not stored.startswith(packet(PACKET[states[k]])) or value != "0":
            raise AssertionError((k, stored, value))
        if (pattern == SPATIAL) != yes:
            raise AssertionError((k, pattern == SPATIAL, yes))
        if modes[k] == 3 and (level == "0") != yes:
            raise AssertionError((k, level, yes))
        if pattern == SPATIAL:
            fired.append(k*UNIT+MARK)
    if not short and not raw[-1].startswith(packet(PACKET[states[-1]])):
        raise AssertionError((raw[-1], states[-1]))
    if scan and tuple(starts(column)) != tuple(fired):
        raise AssertionError((tuple(starts(column)), fired))
    return name, tuple(fired), None if short else states[-1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("events", nargs="?", default="01")
    parser.add_argument("--start", type=int, default=3, help="initial matched suffix length")
    parser.add_argument("--slot", type=int, default=0, help="initial timer slot")
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    result = replay(args.events, start=args.start, slot=args.slot,
                    short=args.short, scan=args.scan)
    print(result[0], "alarm dates", result[1], "final state", result[2])
