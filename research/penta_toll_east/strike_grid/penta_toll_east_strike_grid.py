"""Recurring Strike alarms from two-cell predicates on an unedited Rule 30 row."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import findall

from research.forward_loom.b75_meter.forward_loom_b75_meter import UNIT, _custom
from research.forward_loom.b75_strike.forward_loom_b75_strike import MARK, OPS, SENSOR, SPATIAL, START, expand, starts
from research.hidden_tile.holly_home.hidden_tile_holly_home import SPIN, load
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.general.orbits.orbits import sample
from research.penta_toll.overview.penta_toll import put
from research.penta_toll_east.overview.penta_toll_east import LOW
from research.penta_toll_east.duet.penta_toll_east_duet import opening
from research.penta_toll.station.penta_toll_station import CLOCK, PACKETS, PERIOD, bits
from research.general.rule30.rule30 import Row

EARLY = ((1, 0),)*2 + tuple((k, 0) for k in (0, 0, 1, 6, 0, 2))
LATE = ((1, 36), (1, 21)) + ((1, 0),)*17 + ((0, 0),)*5 + ((6, 0),)
GAP = 113211
PLAIN = 10


def lyric(k):
    """The western mask for slot k, fixed independently of any eastern input."""
    return 8 if k % 14 == 5 else 0


@lru_cache(maxsize=1)
def keys():
    """Only the two western commands are shared with the Lean certificates."""
    src = (REPO_ROOT/"Rule30"/"PentaTollEastStrikeGridGate.lean").read_text()
    table = src.split("def keys ", 1)[1].split("][m.val]!", 1)[0]
    pairs = tuple((int(a), int(b)) for a, b in findall(r"\((\d+),\s*(\d+)\)", table))
    if len(pairs) != 21:
        raise ValueError("expected sixteen Boolean and five memory command pairs")
    return pairs


def _cards(cards, y, backend):
    for op, extra in reversed(cards):
        pre, post = OPS[op]
        y = _custom(expand(pre), expand(post)+(SPIN,)*extra, 1031+6*extra, y, backend)
    return y


def _return(future, backend):
    y = future
    for _ in range(21):
        y = load((CLOCK,), y, backend)
        y = put(y, 136166, 18, backend)
    y = load((317125, 140453), y, backend)
    y = _custom((), (SPIN,)*5, 1274, y, backend)
    return y


@lru_cache(maxsize=2)
def _remainder(future, backend, early=EARLY, late=LATE):
    y = _cards(late, _return(future, backend), backend)
    y = _custom((SPIN,)*7, (SPIN,)*34, 1247, y, backend)
    return _cards(early, y, backend)


def _primary(pair, future, backend):
    return _custom(pair+(SPIN,)*5, (SPIN,)*34, 1247, future, backend)


@lru_cache(maxsize=4)
def western(masks, backend="auto"):
    """Prepare the exact needed prefix by loading slots in reverse order."""
    if not masks or any(m not in range(16) for m in masks):
        raise ValueError("expected a nonempty tuple of four-bit masks")
    y = ""
    for m in reversed(masks):
        y = _primary(keys()[m], _remainder(y, backend), backend)
        y = opening(y, backend)
        for _ in range(3):
            y = load((CLOCK,), y, backend)
            y = put(y, 136166, 18, backend)
        y = load(LOW, y, backend)
    if len(y) != UNIT*len(masks):
        raise AssertionError("wrong western prefix length")
    return y


def seed(data, masks=(PLAIN,), backend="auto"):
    """A finite eastern patch starting at site 8, followed by a blank tail."""
    if set(data)-{"0", "1"}:
        raise ValueError("expected a binary eastern patch")
    y = western(tuple(masks), backend)
    return Row(y+bits(PACKETS[1], 8)+data, -len(y))


@dataclass(frozen=True)
class Slot:
    mask: int
    early: int
    late: int
    returned: int
    pin: int
    primary: bool
    marker: bool


@lru_cache(maxsize=4)
def _gate_prefix(mask, backend):
    return _primary(keys()[mask], "", backend)


def check_gate(mask, state, backend="auto"):
    """Test one launch with a legal incoming Toll packet and no later edits."""
    if mask not in range(16) or state not in range(4):
        raise ValueError("expected a four-bit mask and a two-bit packet index")
    y = _gate_prefix(mask, backend)
    row = Row(y+bits(PACKETS[state], 8), -len(y))
    points = [(19, -8, 1), (91, -42, 11), (MARK, START, len(SPATIAL))]
    name, (pin, phase, word) = sample(row, points, backend)
    want = mask >> state & 1
    if (int(pin) != want or not phase.startswith(packet(0 if want else 6))
            or (word == SPATIAL) != bool(want)):
        raise AssertionError((mask, state, pin, phase, word == SPATIAL))
    return name, int(pin)


def _scan(row, points, backend):
    # Last tick whose entire sensor cone fits the prepared western prefix.
    end = -row.start+SENSOR
    windows = sorted(points+[(t, SENSOR, 1) for t in range(end+1)])
    name, raw = sample(row, windows, backend)
    column = "".join(v for (_, i, _), v in zip(windows, raw) if i == SENSOR)
    hits = set(starts(column))
    paired = sorted(t for t in hits if t+GAP in hits)
    return name, [v for (_, i, _), v in zip(windows, raw) if i != SENSOR], paired


def replay(data, masks=(PLAIN,), backend="auto", *, scan=False):
    """Check the raw pickups, pin, words and packet recovery in each slot."""
    masks = tuple(masks)
    row = seed(data, masks, backend)
    points = []
    for k in range(len(masks)):
        t = k*UNIT
        points.extend(((t+69108, 168, 4), (t+69116, 165, 1), (t+PERIOD, 0, 8),
                       (t+PERIOD+19, -8, 1), (t+PERIOD+91, -42, 11),
                       (t+PERIOD+MARK, START, len(SPATIAL)),
                       (t+PERIOD+MARK+GAP, START, len(SPATIAL)), (t+UNIT, 0, 8)))
    if scan:
        name, raw, paired = _scan(row, points, backend)
    else:
        name, raw = sample(row, points, backend)
    slots = []
    for k, mask in enumerate(masks):
        prefix, later, head, pin, phase, word, marker, reset = raw[8*k:8*k+8]
        state = int(prefix[0]) + 2*(1-int(later))
        if prefix[2] != prefix[3] and head[4] != prefix[1]:
            raise AssertionError(("guarded second bit", k, prefix, head))
        if head != bits(PACKETS[state], 8) or reset != bits(PACKETS[1], 8):
            raise AssertionError(("packet", k, head, state, reset))
        want = mask >> state & 1
        if int(pin) != want or not phase.startswith(packet(0 if want else 6)):
            raise AssertionError(("contact", k, pin, phase, want))
        entry = Slot(mask, int(prefix[0]), int(later), state, int(pin),
                     word == SPATIAL, marker == SPATIAL)
        if entry.primary != bool(want) or not entry.marker:
            raise AssertionError(("words", k, entry))
        slots.append(entry)
    if scan:
        expected = [UNIT*k+PERIOD+MARK for k, s in enumerate(slots) if s.primary]
        if paired != expected:
            raise AssertionError(("sensor", paired, expected))
    return name, tuple(slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="0000011")
    parser.add_argument("--masks", nargs="+", type=int, default=[PLAIN],
                        help="one integer from 0 to 15 per slot")
    parser.add_argument("--lyric", type=int, metavar="SLOTS",
                        help="use the mod-14 gate schedule for this many slots")
    parser.add_argument("--scan", action="store_true",
                        help="also check all complete paired windows at the fixed sensor")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    masks = args.masks if args.lyric is None else [lyric(k) for k in range(args.lyric)]
    engine, entries = replay(args.data, masks, args.backend, scan=args.scan)
    print(engine)
    for k, entry in enumerate(entries):
        print(k, entry)
