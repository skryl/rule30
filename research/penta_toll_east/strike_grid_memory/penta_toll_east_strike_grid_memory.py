"""One stored bit and one new eastern pickup on each unedited Strike Grid slot."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import findall

from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ARRIVE, OPS, advance, packet
from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid.penta_toll_east_strike_grid import (
    GAP, MARK, PERIOD, SENSOR, SPATIAL, START, UNIT, _primary, _remainder, _scan, keys,
)
from research.penta_toll_east.overview.penta_toll_east import opening
from research.penta_toll_east.duet.penta_toll_east_duet import DATE, DIST, KEYS, PATCH, SEND, SPIN, WIRE, preload, stock, word
from research.penta_toll.station.penta_toll_station import CLOCK, commands as station_commands, load, put
from research.penta_toll.eye_latch.penta_toll_eye_latch import HOLD, PACKETS, PICKUP, bits, install
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row

# Values 0 to 3 match stored + 2*fresh. The last two mute or emit the write.
MUTE = 4
ECHO = 5
LEADS = (18, 19, 20, 17, 16)
PHASES = ((0, 3, 6, 1), (6, 0, 7, 3), (8, 2, 0, 5), (7, 3, 1, 0), (5, 2, 8, 6))


def latch(k):
    """At phase 5 store OR, elsewhere retain the saved bit. Always emit the result."""
    return ECHO, 14 if k % 14 == 5 else 10


def program(delay=0, pair="11", repeats=1):
    """Store, retain for delay slots, compare and write XOR, then repeat."""
    if delay < 0 or repeats < 1 or len(pair) != 2 or set(pair)-{"0", "1"}:
        raise ValueError("expected a nonnegative delay, a binary pair and a positive count")
    target = int(pair[0])+2*int(pair[1])
    return (((MUTE, 12),)+((MUTE, 10),)*delay+((target, 6),))*repeats


@lru_cache(maxsize=2)
def _table(name, expected):
    src = (REPO_ROOT/"Rule30"/"PentaTollEastStrikeGridMemoryPath.lean").read_text()
    raw = src.split("def "+name+" ", 1)[1].split("][", 1)[0]
    rows = tuple(tuple(map(int, line.split(","))) for line in findall(r"\[([0-7,]+)\]", raw))
    if len(rows) != expected or any(len(row) != 8 for row in rows):
        raise ValueError("invalid Strike command table")
    return rows


def _swap(s, i):
    if s == MUTE:
        return i
    return 3 if i == s else s if i == 3 else i


def cards(s, mask, *, inverted=False):
    if s not in range(6) or mask not in range(16):
        raise ValueError("expected a selection in 0..5 and a write table in 0..15")
    if inverted and s != ECHO:
        raise ValueError("inverted readout requires ECHO")
    if s == ECHO:
        m = 1 if inverted else 8
        early_ops = (0, 0, 0, 0, 0, 0, 6, 4)
    else:
        m = sum(((mask >> _swap(s, i)) & 1) << i for i in range(4))
        early_ops = _table("earlyOps", 5)[s]
    early = tuple((op, 0) for op in early_ops)
    tail = tuple((op, 0) for op in _table("lateOps", 16)[m])
    return early, ((0, 36), (0, 21))+((0, 0),)*15+tail


def _execute(ops, phase):
    j = (ARRIVE[phase]+34) % 9
    for op, extra in ops:
        pre, post = OPS[op]
        j = (advance(post, ARRIVE[advance(pre, j)])+extra) % 9
    return j


def route(s, mask, i, *, inverted=False):
    """Finite independent phase check for any selector, write table and packet."""
    early, late = cards(s, mask, inverted=inverted)
    if i not in range(4):
        raise ValueError("expected a two-bit packet")
    high = ((mask >> i) & 1) ^ inverted
    launch = (0 if high else 6) if s == ECHO else PHASES[s][i]
    marker = (_execute(early, launch)+7) % 9
    exit_phase = _execute(late, marker)
    return launch, marker, exit_phase


@lru_cache(maxsize=4)
def western(commands, backend="auto"):
    if not commands:
        raise ValueError("expected at least one slot")
    y = ""
    for s, mask in reversed(commands):
        body = _remainder(y, backend, *cards(s, mask))
        y = _primary(keys()[mask if s == ECHO else LEADS[s]], body, backend)
        y = install(HOLD, y, backend)
    if len(y) != UNIT*len(commands):
        raise AssertionError("wrong western prefix length")
    return y


PAIRED_FACE = 0x9010672cb25b32739b853e6cfc8d188e037113eadac6843954a806ec01b665752d29b99511e01339af0d35475e8511ddfc22a5d4d


def recover_face():
    """Recover the new face backwards and verify all 64 exposed words plus bypass."""
    core = REPO_ROOT/"Rule30"/"PentaTollEastDuetCore.lean"
    line = next(line for line in core.read_text().splitlines() if line.startswith("def jam "))
    messages = tuple(int(k, 16) for k in findall(r"0x[0-9a-f]+", line))
    if len(messages) != 4:
        raise ValueError("expected four Duet messages")
    low = (1 << 416)-1
    mask = (1 << 426)-1

    def read(face, word):
        fixed = _evolve(face | (2 << 426), 2) & mask
        return _evolve(fixed | (word << 426), 8) & low

    # Bits 416..423 are free, 424..425 must be low. With the fixed
    # rim, each output bit equals the corresponding face bit XOR a
    # function of higher sites. Solve from right to left.
    face = 9 << 416
    for i in reversed(range(416)):
        face |= (read(face, 0) ^ messages[3]) & (1 << i)
    for w in range(64):
        out = read(face, w)
        later = (out >> 415) & 1
        if out != messages[2 if (w & 1 and not later) else 3]:
            raise AssertionError(("Paired gate", w))
        if w & 3 == 1 and later:
            raise AssertionError(("Paired neighbor", w))
    x = face
    for t, pair in enumerate((3, 0, 2, 1, 3, 0, 2, 1, 3, 0)):
        if _evolve(face, t) & 3 != (WIRE >> (2*t)) & 3:
            raise AssertionError(("western clock", t))
        x = _evolve(x | (pair << 426), 1) & mask
    if x & low != messages[2]:
        raise AssertionError("stored grant did not bypass the pickup")
    return face


def _paired_opening(future, backend):
    # Duet's landing, pair trace and western rim with the new 426-site face.
    target = load(KEYS, future, backend)
    pairs = tuple((WIRE >> (2*t)) & 3 for t in range(314))
    y = preload(target, 314, pairs, backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(PAIRED_FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y+"0"*1280, backend)
    y = load((SPIN,)*4, y, backend)
    return put(y, 1120577, 22, backend)


def paired_western(commands, backend="auto"):
    """Hold at site 168, then use both Duet coordinates on enabled slots."""
    if any(c not in ((ECHO, 14), (ECHO, 10)) for c in commands):
        raise ValueError("expected OR or hold commands")
    return east_western(commands, backend, paired=True)


def heartbeat_western(commands, backend="auto"):
    """Pulse every slot until the first authorized 10. Keep the stop bit."""
    if any(c not in ((ECHO, 14), (ECHO, 10)) for c in commands):
        raise ValueError("expected OR or hold commands")
    return east_western(commands, backend, paired=True, inverted=True)


@lru_cache(maxsize=4)
def east_western(commands, backend="auto", *, paired=False, inverted=False):
    """Use the original site 168 while waiting for a permanent grant."""
    if not commands:
        raise ValueError("expected at least one slot")
    y = ""
    for s, mask in reversed(commands):
        enabled = paired and (s, mask) == (ECHO, 14)
        if enabled:
            mask = 8
        body = _remainder(y, backend, *cards(s, mask, inverted=inverted))
        lead = (mask ^ 15) if inverted else mask
        y = _primary(keys()[lead if s == ECHO else LEADS[s]], body, backend)
        y = _paired_opening(y, backend) if enabled else opening(y, False, backend)
        for _ in range(3):
            y = load((CLOCK,), y, backend)
            y = put(y, 136166, 18, backend)
        y = load(station_commands("report", (2, 2, 3, 3), 0), y, backend)
    if len(y) != UNIT*len(commands):
        raise AssertionError("wrong western prefix length")
    return y


@dataclass(frozen=True)
class Slot:
    before: int
    pickup: int
    pin: int
    primary: bool
    marker: bool
    after: int
    neighbor: int | None = None
    later: int | None = None


def replay(data, commands=program(), initial=0, backend="auto", *,
           scan=False, east=False, paired=False, heartbeat=False):
    """Check whole slots in one raw Rule 30 orbit, including both physical words."""
    if set(data)-{"0", "1"} or initial not in (0, 1):
        raise ValueError("expected binary data and one initial bit")
    commands = tuple(commands)
    build = paired_western if paired else east_western if east else western
    if heartbeat:
        paired, build = True, heartbeat_western
    y = build(commands, backend)
    offset, site = (69108, 168) if east or paired else PICKUP
    row = Row(y+bits(PACKETS[initial], 8)+data, -len(y))
    points = []
    for k in range(len(commands)):
        t = k*UNIT
        points.append((t+offset, site, 2 if paired else 1))
        if paired:
            points.append((t+69116, 165, 1))
        points.extend(((t+PERIOD, 0, 8), (t+PERIOD+19, -8, 1), (t+PERIOD+91, -42, 11),
                       (t+PERIOD+MARK, START, len(SPATIAL)),
                       (t+PERIOD+MARK+486, SENSOR-1, 2),
                       (t+PERIOD+MARK+GAP, START, len(SPATIAL)), (t+UNIT, 0, 8)))
    if scan:
        name, raw, found = _scan(row, points, backend)
    else:
        name, raw = sample(row, points, backend)
    q = initial
    slots = []
    for k, (s, m) in enumerate(commands):
        width = 9 if paired else 8
        pickup, *extra, head, pin, phase, word, mark_bit, marker, saved = raw[width*k:width*(k+1)]
        first = int(pickup[0])
        neighbor = later = None
        if (east or paired) and q and first:
            raise AssertionError(("bypass failed to clear first pickup", k))
        if paired and m == 14:
            neighbor = int(pickup[1])
            later = int(extra[0])
            high = q or (first and not later)
            if high != (not later) or (first and not neighbor and later):
                raise AssertionError(("qualification", k, q, first, neighbor, later))
            i, m = (3 if high else 1), 8
        else:
            i = 1 if (east or paired) and q else q+2*first
        launch, second, end = route(s, m, i, inverted=heartbeat)
        value = (m >> i) & 1
        if head != bits(PACKETS[i], 8) or saved != bits(PACKETS[value], 8):
            raise AssertionError(("packet", k, head, saved, i, value))
        if not phase.startswith(packet(launch)) or end != (2 if value else 4):
            raise AssertionError(("phase", k, phase, launch, end, value))
        slot = Slot(q, first, int(pin), word == SPATIAL, marker == SPATIAL,
                    value, neighbor, later)
        expected = (bool(value) != heartbeat) if s == ECHO else i == s
        if not (slot.pin == slot.primary == expected == (launch == 0)):
            raise AssertionError(("contact", k, slot))
        if (mark_bit[1] == "1") == slot.primary:
            raise AssertionError(("missing beat", k, slot, mark_bit))
        if slot.marker != (second == 0) or (slot.primary and not slot.marker):
            raise AssertionError(("marker", k, slot))
        slots.append(slot)
        q = value
    if scan:
        expected = [UNIT*k+PERIOD+MARK for k, s in enumerate(slots) if s.primary]
        if found != expected:
            raise AssertionError(("sensor", found, expected))
    return name, tuple(slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="0000011")
    parser.add_argument("--initial", type=int, default=0)
    parser.add_argument("--pair", default="11", help="chronological target pair")
    parser.add_argument("--delay", type=int, default=0, help="intervening slots")
    parser.add_argument("--repeats", type=int, default=1)
    parser.add_argument("--latch", type=int, metavar="SLOTS", help="use the mod-14 latch program")
    entrances = parser.add_mutually_exclusive_group()
    entrances.add_argument("--east", action="store_true", help="use the site 168 latch entrance")
    entrances.add_argument("--paired", action="store_true", help="use both 168 and 165 for grants")
    entrances.add_argument("--heartbeat", action="store_true", help="pulse until a paired grant")
    parser.add_argument("--scan", action="store_true", help="check the vertical detector too")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if (args.paired or args.east or args.heartbeat) and args.latch is None:
        parser.error("--paired, --east and --heartbeat require --latch SLOTS")
    commands = (program(args.delay, args.pair, args.repeats) if args.latch is None
                else tuple(latch(k) for k in range(args.latch)))
    engine, entries = replay(args.data, commands, args.initial, args.backend,
                             scan=args.scan, east=args.east, paired=args.paired,
                             heartbeat=args.heartbeat)
    print(engine)
    for k, entry in enumerate(entries):
        print(k, entry)
