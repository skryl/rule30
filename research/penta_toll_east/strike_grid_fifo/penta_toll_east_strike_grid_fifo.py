"""A bounded FIFO that either repeats 11 → 1 → 11 or writes 0 and drains."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import VERTICAL
from research.general.orbits.orbits import sample
from research.penta_toll_east.overview.penta_toll_east import opening
from research.penta_toll_east.strike_grid.penta_toll_east_strike_grid import (
    CLOCK, GAP, MARK, PACKETS, PERIOD, SENSOR, UNIT, _primary, _remainder, bits, keys,
    load, put,
)
from research.penta_toll_east.strike_grid_memory.penta_toll_east_strike_grid_memory import LEADS, PHASES, _execute, cards
from research.penta_toll.station.penta_toll_station import commands
from research.general.rule30.rule30 import Row

WORDS = ("0", "1", "", "11")
TARGET = (3, 1, 0, 2)
CLOSED_TARGET = (1, 4, 1, 0)
CLOSED_PACKET = (3, 4, 0, 1)
BELL_PACKET = (0, 2, 1, 3)
DRAIN_TARGET = (3, 1, 0, 2, 1)
GATE_TARGETS = {
    "00": (3, 1, 3, 2, 1), "01": DRAIN_TARGET,
    "10": (0, 1, 3, 2, 1), "11": (0, 1, 0, 2, 1),
}
REFERENCE_TARGET = (1, 0, 1, 4, 0)
DRAIN_PHASES = (6, 0, 8, 5, 3)
PHASE = (4, 2, 5, 3, 6)
EARLY, _LATE = cards(1, 0)
LATE = _LATE[:-8] + tuple((op, 0) for op in (0, 0, 0, 0, 2, 1, 3, 7))
DRAIN_EARLY = tuple((op, 0) for op in (0, 0, 0, 3, 1, 3, 7, 5))
DRAIN_LATE = _LATE[:-8] + tuple((op, 0) for op in (0, 0, 0, 6, 1, 2, 7, 5))
GATE_TAILS = {
    gate: _LATE[:-8]+tuple((op, 0) for op in ops)
    for gate, ops in {
        "00": (0, 6, 0, 3, 7, 0, 3, 7),
        "10": (0, 0, 0, 0, 6, 0, 7, 5),
        "11": (0, 0, 0, 6, 5, 6, 4, 1),
    }.items()
}
GATE_TAILS["01"] = DRAIN_LATE
REFERENCE_LATE = _LATE[:-8] + tuple((op, 0) for op in (0, 6, 0, 3, 7, 3, 4, 1))
CLOSED_LATE = _LATE[:-8] + tuple((op, 0) for op in (0, 0, 0, 3, 5, 5, 7, 5))


def step(word, pickup):
    """Remove the head, appending only on a singleton one."""
    if word not in WORDS or pickup not in (0, 1):
        raise ValueError("expected a queue word and a bit")
    return word[1:] + (("0" if pickup else "11") if word == "1" else "")


def _tail(closed, drain, gate):
    if gate not in GATE_TAILS or (gate != "01" and (not drain or closed)):
        raise ValueError("a gate needs the open five-packet receiver")
    if drain and not closed:
        return GATE_TAILS[gate]
    if drain:
        return REFERENCE_LATE
    return CLOSED_LATE if closed else LATE


def flight(i, closed=False, drain=False, *, gate="01"):
    """Physical first launch, second launch and final landing phases."""
    phases = DRAIN_PHASES if drain else PHASES[1]
    if i not in range(len(phases)):
        raise ValueError("invalid launch or packet")
    first = phases[i]
    marker = (_execute(DRAIN_EARLY if drain else EARLY, first)+7) % 9
    tail = _tail(closed, drain, gate)
    return first, marker, _execute(tail, marker)


@lru_cache(maxsize=8)
def western(backend="auto", closed=False, bell=False, drain=False, *, wide=False, depth=1,
            gate="01", following=None):
    """Construct the needed western cells for one or more physical commands."""
    if bell and (closed or drain):
        raise ValueError("choose one FIFO receiver")
    if depth < 1:
        raise ValueError("need at least one slot")
    depth = max(depth, 2 if wide else 1)
    if isinstance(following, tuple):
        if len(following) != depth-1:
            raise ValueError("one gate per following slot")
        rest = following
    else:
        rest = (following or gate,)*(depth-1)
    future = (western(backend, closed, bell, drain, depth=depth-1,
                      gate=rest[0], following=rest[1:]) if rest else "")
    tail = _tail(closed, drain, gate)
    mode, dest = ("high", (0, 0, 3, 2)) if closed else ("report", (0, 0, 2, 3))
    if closed and drain:
        dest = (3, 1, 0, 2)
    elif bell or drain:
        dest = (1 if drain else 3, 2, 3, 0)
    return _frame(future, backend, drain, tail, mode, dest)


def _frame(future, backend, drain, tail, mode, dest):
    body = _remainder(future, backend, DRAIN_EARLY if drain else EARLY, tail)
    y = _primary((27566, 286418) if drain else keys()[LEADS[1]], body, backend)
    y = opening(y, False, backend)
    for _ in range(3):
        y = load((CLOCK,), y, backend)
        y = put(y, 136166, 18, backend)
    y = load(commands(mode, dest, 0), y, backend)
    if len(y) != UNIT+len(future):
        raise AssertionError("wrong western prefix length")
    return y


PREFIX_TAILS = {
    k: _LATE[:-8]+tuple((op, 0) for op in ops)
    for k, ops in {
        "0": (0, 0, 0, 0, 0, 1, 2, 4),
        "1": (0, 0, 0, 0, 0, 0, 2, 6),
        "E": (0, 0, 0, 0, 0, 1, 3, 3),
        "A": (0, 0, 0, 0, 0, 0, 6, 4),
    }.items()
}


@lru_cache(maxsize=32)
def prefix_stock(program, backend="auto", *, append=True):
    """Load 0/1 next-head commands, E for end, R for repeating feedback."""
    if not program or set(program)-set("01ER"):
        raise ValueError("expected a nonempty string of 0, 1, E and R")
    future = prefix_stock(program[1:], backend, append=append) if len(program) > 1 else ""
    cmd = program[0]
    if cmd == "R":
        tail, dest = REFERENCE_LATE, (3, 1, 0, 2)
    else:
        tail = PREFIX_TAILS["A" if append and cmd == "E" else cmd]
        dest = (1, 0, 1, int(append))
    return _frame(future, backend, True, tail, "high", dest)


@dataclass(frozen=True)
class Slot:
    before: str
    pickup: int
    label: int
    pulse: bool
    after: str


TAPS = tuple(82+505*i for i in range(8))
SPAN = GAP+TAPS[-1]+1


def probe_starts(column):
    """Find every complete 18-tap observation without assuming the slot phase."""
    if set(column)-{"0", "1"}:
        raise ValueError("expected binary observations")
    raw = int(column[::-1], 2) if column else 0
    hits = ~(raw >> 486)
    for t in TAPS:
        hits &= raw >> t
    hits &= hits >> GAP
    while hits:
        bit = hits & -hits
        yield bit.bit_length()-1
        hits ^= bit


def sweep_site(t):
    """Predetermined path from the low 20 bits of the tick."""
    r = t % (2*UNIT)
    return -8 if r == UNIT+PERIOD+19 else -17 if r == PERIOD+19 else -UNIT


def sweep_starts(column):
    """Find 10 at lag one slot in a moving listener's raw samples."""
    if set(column)-{"0", "1"}:
        raise ValueError("expected binary observations")
    if len(column) <= UNIT:
        return
    raw = int(column[::-1], 2)
    hits = raw & ~(raw >> UNIT) & ((1 << (len(column)-UNIT))-1)
    while hits:
        bit = hits & -hits
        yield bit.bit_length()-1
        hits ^= bit


def replay(data, count=4, backend="auto", *, initial="11", closed=False, bell=False,
           drain=False, scan=False, sweep=False, guard=0, gate="01"):
    """Carry the exact eastern cone across slots. The western command returns on each."""
    if count < 1 or initial not in WORDS or set(data)-{"0", "1"}:
        raise ValueError("expected positive slot count, queue word, and binary eastern data")
    if guard < 0 or (guard and (not drain or closed)):
        raise ValueError("a startup guard needs the open five-packet receiver")
    if sweep and not drain:
        raise ValueError("the moving test needs a five-packet receiver")
    _tail(closed, drain, gate)

    def select(j):
        return "00" if j < 2*guard else gate

    def stock_at(j):
        wide = scan or sweep
        following = select(j+1) if wide and select(j+1) != select(j) else None
        return western(backend, closed, bell, drain, wide=wide, gate=select(j), following=following)

    encode = CLOSED_PACKET if closed else BELL_PACKET if bell or drain else range(4)
    q = initial
    # The final SPAN−1 ticks complete every start inside the last slot.
    bound = count*UNIT + (SPAN-1 if scan else 8)
    east = (bits(PACKETS[encode[WORDS.index(q)]], 8)+data).ljust(bound, "0")[:bound]
    result, blocks, trajectory = [], [], []
    for k in range(count):
        stock = stock_at(k)
        if drain:
            target = REFERENCE_TARGET if closed else GATE_TARGETS[select(k)]
        else:
            target = CLOSED_TARGET if closed else TARGET
        row = Row(stock+east, -len(stock))
        if east[:8] != bits(PACKETS[encode[WORDS.index(q)]], 8):
            raise AssertionError(("stored queue", k, q, east[:8]))
        points = [(69108, 168, 1), (PERIOD, 0, 8), (PERIOD+19, -17, 10)]
        moving = sweep and k >= 2*guard
        if scan:
            points.extend((t, SENSOR, 1) for t in range(UNIT))
        else:
            points.extend((PERIOD+MARK+gap+j, SENSOR, 1)
                          for gap in (0, GAP) for j in range(len(VERTICAL)))
        if moving:
            points.extend((t, -UNIT, 1) for t in range(UNIT))
        if scan or moving:
            points.sort()
        points.append((UNIT, 0, len(east)-UNIT))
        name, raw = sample(row, points, backend)
        pickup, head, strip, east = [v for (_, j, _), v in zip(points, raw)
                                     if j != SENSOR and j != -UNIT]
        pin = strip[-1]
        if drain and strip[0] != "0":
            raise AssertionError(("reference low", k, strip))
        if moving:
            band = "".join(v for (_, j, _), v in zip(points, raw) if j == -UNIT)
            d = PERIOD+19
            actual = strip[sweep_site(UNIT*k+d)+17]
            trajectory.append(band[:d]+actual+band[d+1:])
        column = "".join(v for (_, j, _), v in zip(points, raw) if j == SENSOR)
        if scan:
            blocks.append(column)
            column = "".join(column[t:t+len(VERTICAL)]
                             for t in (PERIOD+MARK, PERIOD+MARK+GAP))
        pickup = int(pickup)
        if q == "1":
            label = 2*pickup
        elif drain and q == "0":
            label = 4
        else:
            label = 1 if (q == "11") != (bell or drain) else 3
        first, second, last = flight(label, closed, drain, gate=select(k))
        if head != bits(PACKETS[label], 8):
            raise AssertionError(("incoming label", k, q, pickup, label, head))
        pulse = q == "" if drain else q in ("", "0") if bell else q == "11"
        if (pulse != (pin == "1") or pulse != (column == VERTICAL*2)
                or pulse != (column[486] == "0")
                or pulse != (first == 0) or pulse != (second == 0)):
            raise AssertionError(("heartbeat", k, q, pickup, pin, first, second))
        new = step(q, 0 if closed else int(select(k)[pickup]))
        i = encode[WORDS.index(new)]
        if (i != target[label] or last != PHASE[i] or east[:8] != bits(PACKETS[i], 8)):
            raise AssertionError(("return", k, i, last, east[:8]))
        result.append(Slot(q, pickup, label, pulse, new))
        q = new
    if scan:
        stock = stock_at(count)
        samples = ((t, SENSOR, 1) for t in range(SPAN-1))
        _, tail = sample(Row(stock+east, -len(stock)), samples, backend)
        blocks.append("".join(tail))
        found = list(probe_starts("".join(blocks)))
        expected = [UNIT*k+PERIOD+MARK for k, s in enumerate(result) if s.pulse]
        if found != expected:
            raise AssertionError(("sparse sensor", found, expected))
    if sweep:
        found = [2*guard*UNIT+t for t in sweep_starts("".join(trajectory))]
        expected = [UNIT*k+PERIOD+19 for k in range(2*guard, count-1) if k%2 and result[k].pulse]
        if found != expected:
            raise AssertionError(("moving sensor", found, expected))
    return name, tuple(result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="")
    parser.add_argument("--count", type=int, default=4)
    select = parser.add_mutually_exclusive_group()
    select.add_argument("--reference", action="store_true", help="closed post-drain control")
    select.add_argument("--drain", action="store_true", help="pulse exclusively after drain")
    select.add_argument("--bell", action="store_true", help="pulse on each terminal slot")
    select.add_argument("--closed", action="store_true", help="ignore the eastern pickup")
    parser.add_argument("--initial", choices=WORDS, default="11")
    parser.add_argument("--scan", action="store_true", help="check all 18-tap start times")
    parser.add_argument("--sweep", action="store_true", help="scan moving path after startup")
    parser.add_argument("--guard", type=int, default=0, help="mute this many cycles of two slots")
    parser.add_argument("--gate", choices=GATE_TARGETS, default="01", help="post-guard pickup gate")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, entries = replay(args.data, args.count, args.backend, initial=args.initial,
                             closed=args.closed or args.reference, bell=args.bell,
                             drain=args.drain or args.reference, scan=args.scan,
                             sweep=args.sweep, guard=args.guard, gate=args.gate)
    print(engine)
    for index, entry in enumerate(entries):
        print(index, entry)
