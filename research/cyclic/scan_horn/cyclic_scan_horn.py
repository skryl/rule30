"""Two generated words decide a fixed heartbeat after an arbitrary live FIFO delay."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.cyclic.scan_twin.cyclic_scan_twin import as_pair, number, validate
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import OPS, PERIOD, pack_turn, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

RULES = ("0100", "1000", "0000", "0010")
INITIAL = (7, 2, 0, 1)
MIDDLE = (1, 6, 2, 8)
STORED = (3, 0, 1, 6)
CODES = ((5, 2, 6, 18), (5, 2, 1, 18), (5, 0, 8, 12),
         (5, 2, 20, 22), (5, 1, 9, 4), (5, 20, 11, 12))
AUX = {9: ((), (0, 2), True), 11: ((0,), (0, 0, 0), True),
       12: ((0,), (2,), True), 18: ((2, 0), (), True),
       20: ((), (0, 2, 0), False), 22: ((0,), (0, 2), False)}
TICKS = 4*PERIOD


def dates(p, q):
    """Candidate visits. The control cannot see the live pair."""
    if min(p, q) < 0:
        raise ValueError("both lengths must be nonnegative")
    return 2*p+q+4, 2*p+2*q+5


def tape(p, q, ab):
    dates(p, q)
    a, b = as_pair(number(ab))
    return f"00{1-b}{b}0{a}{1-a}0"+"0010"*p+f"00{b}0"*q


def delete(data):
    """Four ordinary source steps, without consulting any phase table."""
    for rule in RULES:
        if data:
            data = data[1:]+(rule if data[0] == "1" else "")
    return data


def phase(p, q, ab, j):
    early, late = dates(p, q)
    z = number(ab)
    if j < early:
        return (INITIAL if not j else MIDDLE if j == 1 else STORED)[z]
    a, b = as_pair(z)
    if b and j < late:
        return 1 if a else 7
    return (5, 0)[(j-(late if b else early)) % 2] if a else 4


def move(p, q, j):
    early, late = dates(p, q)
    if j in (0, 1):
        return CODES[j]
    if j+1 < early:
        return CODES[2]
    if j+1 == early:
        return CODES[3]
    return CODES[5 if j+1 == late else 4]


def positions(p, q, j):
    first = 2+p+q
    if j == 0:
        return -6, -5, 7, 4
    if j == 1:
        return -6, 3, 5, -5
    if j < 2+p:
        return -6, -5, -3, -4
    if j <= first:
        return -6, -5, 7, -4
    if j == first+1:
        return 5, -6, -5, -4
    if j < dates(p, q)[0]:
        return -7, -6, -5, -4
    return 0, 3, -6, -5


@lru_cache(maxsize=3)
def west(p, q, through, backend):
    """One extra turn covers the final sensor and spatial windows."""
    y = ""
    for k in reversed(range(4*through+1)):
        op = move(p, q, k//4)[k % 4]
        control = AUX[op] if op in AUX else (*OPS[op], op == 8)
        y = pack_turn(*control, y, backend)
    validate(len(y), PERIOD*(4*through+1), "west")
    return y


def board(p, q, ab, through, *, backend="auto", right="0"):
    if through < 0:
        raise ValueError("negative final visit")
    tip = packet(INITIAL[number(ab)])
    y = west(p, q, through, backend)
    return Row(y+tip, -len(y), right=right)


@dataclass(frozen=True)
class Trace:
    backend: str
    heads: tuple
    phases: tuple
    pair: tuple
    alarms: tuple
    column: str


def replay(p, q, ab, *, through=None, edit=None, right="0", backend="auto"):
    """One continuous orbit. An optional edit flips exactly one generated bit."""
    early, late = dates(p, q)
    if through is None:
        through = late
    flip = None
    if edit is not None:
        if ab not in ("00", "11") or not 2 <= edit < early or edit > through:
            raise ValueError("an edit requires 00 or 11 and a stored-pair visit")
        flip = (edit*TICKS, 7 if ab == "00" else 5)
    row = board(p, q, ab, through, backend=backend, right=right)
    end = through*TICKS+ANCHOR+len(VERTICAL)
    windows = [(t, SENSOR, 1) for t in range(end)]
    for k in range(4*through+1):
        windows.append((k*PERIOD+ANCHOR, START, len(SPATIAL)))
    for j in range(through+1):
        windows.append((j*TICKS, -7, 18))
        windows.append((j*TICKS+1009, -529, 1))
    windows.sort()
    engine, values = sample(row, windows, backend, flip=flip)
    column = "".join(v for (_, x, _), v in zip(windows, values) if x == SENSOR)
    spatial = tuple(t for (t, x, _), v in zip(windows, values) if x == START and v == SPATIAL)
    occupied = {t//TICKS: v for (t, x, _), v in zip(windows, values) if x == -529}
    heads, phases, pair, expected = [], [], [], []
    data = tape(p, q, ab)
    target = tape(p, q, "01")
    for (t, x, _), cells in zip(windows, values):
        if x != -7:
            continue
        j = t//TICKS
        if edit == j:
            # orbit_fast samples the pre-edit row on that one tick.
            pin = flip[1]+7
            validate(cells[pin], ab[0], ("site before edit", j))
            cells = cells[:pin]+str(1-int(cells[pin]))+cells[pin+1:]
            ab = "01"
            data = target
        s = phase(p, q, ab, j)
        validate(cells[7:7+len(packet(s))], packet(s), ("state", j))
        current = "".join(cells[i+7] for i in positions(p, q, j))
        validate(current, data[:4] if data else "0000", ("current head", j))
        present = str(int(bool(data)))
        validate(occupied[j], present, ("occupancy", j))
        validate(column[t+MARK], present, ("heartbeat", j))
        validate(s == 4, not data, ("empty", j))
        if 2 <= j < early:
            validate(cells[12]+cells[14], ab, ("stored append pair", j))
        if not data:
            expected.append(t+ANCHOR)
        heads.append(current if data else "")
        phases.append(s)
        pair.append(cells[12]+cells[14])
        data, target = delete(data), delete(target)
    alarms = tuple(starts(column))
    validate(alarms, tuple(expected), "all sensor ticks")
    validate(spatial, alarms, "spatial anchors")
    return Trace(engine, tuple(heads), tuple(phases), tuple(pair), alarms, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, help="older 0010 blocks")
    parser.add_argument("q", type=int, help="older copies of 00b0")
    parser.add_argument("ab", help="two physical payloads, a then b")
    parser.add_argument("--edit", type=int, help="diagnostic visit for 00 or 11")
    parser.add_argument("--through", type=int)
    args = parser.parse_args()
    try:
        trace = replay(args.p, args.q, args.ab, edit=args.edit, through=args.through)
    except ValueError as exc:
        parser.error(str(exc))
    print("Start", tape(args.p, args.q, args.ab))
    print("  tick   phase  head    x5,x7   high")
    for j, (s, data, pair) in enumerate(zip(trace.phases, trace.heads, trace.pair)):
        print(f"{j*TICKS:6d}     {s}    {data or '----'}      {pair}     {trace.column[j*TICKS+MARK]}")
    print("Alarm starts", trace.alarms)
    print(trace.backend)


if __name__ == "__main__":
    main()
