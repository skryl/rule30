"""Two-register instructions followed by perpetual transport on fixed Rule 30 tails."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_duet as duet
from research.track.spool import spindle_thread as thread
from research.track.spool import spindle_watch as watch
from research.track.spool import spindle_watch_four as four

PERIOD = 334
CARRIER = 0x38E3A8BFCDB6604C860208237490A285FB0F803F7DC476F5D7A4C097FC99107989A695B00E92761EF960
SWAP = (2, 1, 0)
METER = (23, 15, 0x5DB44B)
RELAY = (16, 9, 0xE38E)
MARKS = (0xC00, 0x600, 0x2600, 0x2C00, 0x2300, 0x1300, 0xB00, 0x2B00)


class Board(NamedTuple):
    row: Row
    drive: int
    until: int
    final: int


class Trace(NamedTuple):
    board: Board
    ports: list
    controls: dict
    triples: dict
    totals: dict
    stored: dict
    returns: list


def storage(op):
    if op.startswith(("s0/", "s1/")) and op[3:].isdecimal():
        return 2*int(op[3:])
    return 0


def decode(op):
    if op == "wait":
        return SWAP, SWAP
    if op in ("t0", "t1", "c0", "c1") or (op.startswith(("s0/", "s1/")) and op[3:].isdecimal()):
        plate = (29, 18, 0x1EC6F2CF | (int(op[1]) << 24))
        if op[0] in "cs":
            return (plate,)+(RELAY,)*storage(op)+(METER,)
        return (plate, *four.compiler()["1230"])
    if op not in four.compiler():
        raise ValueError("use t0, t1, c0, c1, s0/n, s1/n, wait or a four-digit table over 0123")
    return four.compiler()[op]


def extent(parts):
    return sum(w for w, _, _ in parts), sum(t for _, t, _ in parts)


@lru_cache(maxsize=1)
def carrier_time():
    """One temporal period of each ray of the pure western background."""
    x = CARRIER
    mask = (1 << PERIOD)-1
    cols = [0]*PERIOD
    for k in range(1503):
        for i in range(PERIOD):
            cols[i] |= ((x >> i) & 1) << k
        y = x | (x << PERIOD)
        x = (y ^ (y >> 1 | y >> 2)) & mask
    if x != CARRIER:
        raise ArithmeticError("carrier return failed")
    return cols


def _column(a, b, bit, ticks):
    col = (a | b) | (bit << ticks)
    step = 1
    while step <= ticks:
        col ^= col >> step
        step *= 2
    return col


@lru_cache(maxsize=32)
def western(resident, k, parts):
    """Compute the exact finite patch, stopping at two synchronized columns.

    Columns are built from the contact westward, then from the program,
    then from the fixed carrier. As soon as two neighbors agree with the
    carrier over the entire history, all remaining columns follow by the
    same inverse recurrence.
    """
    width, duration = extent(parts)
    end = watch.ticks(k)+duration
    if end % 9:
        raise ValueError("unaligned program")
    j = -16*(end//9)+width
    t = watch.ticks(k)
    a, b = watch.contact(resident, k)
    data = []
    for w, d, p in parts:
        mask = (1 << t)-1
        for i in reversed(range(w)):
            col = _column(a, b, (p >> i) & 1, t)
            data.append(str(col & 1))
            a, b = col & mask, a
        for i in range(t, t+d):
            a |= (p & 1) << i
            b |= ((p >> 1) & 1) << i
            p ^= (p >> 1) | (p >> 2)
        t += d
        j -= w
    mask = (1 << end)-1
    repeat = ((1 << (1503*((end+1502)//1503)))-1)//((1 << 1503)-1)
    pure = [(col*repeat) & mask for col in carrier_time()]
    for _ in range(336*end+4):
        if a == pure[j % PERIOD] and b == pure[(j+1) % PERIOD]:
            return j, "".join(reversed(data))
        j -= 1
        bit = (CARRIER >> ((j+16*(end//9)) % PERIOD)) & 1
        col = _column(a, b, bit, end)
        data.append(str(col & 1))
        a, b = col & mask, a
    raise ArithmeticError("western synchronization bound exceeded")


def layout(resident, drive, ops, gates="222"):
    k = len(gates)//4
    if resident not in (0, 1) or drive not in (0, 1):
        raise ValueError("supply one bit for each operand")
    watch.commands(str(int(drive)), k, gates=[gates])
    body = f"{watch.LOAD[resident]:034b}"[::-1]+thread.panel(tuple(map(int, gates)))
    parts = (four.ADAPTER, *(p for op in ops for p in decode(op)))
    padding = 4*(watch.ticks(k)+extent(parts)[1]) % 9
    parts += (SWAP, SWAP)*padding
    width, duration = extent(parts)
    end = watch.ticks(k)+duration
    dest = -16*(end//9)
    origin = dest+width+watch.width(k)
    start, west = western(resident, k, parts)
    left = "".join(str((CARRIER >> ((start-i-1) % PERIOD)) & 1) for i in range(PERIOD))
    return Board(Row(west+body+duet.byte(drive), start, left), origin, end, dest)


def replay(resident, drive, ops, backend="auto", *, gates="222", cycles=4, control=None, hidden=None, relay=0):
    """One orbit. Optional edits toggle one entry control or generated high site."""
    if cycles < 0 or (control is not None and hidden is not None):
        raise ValueError("use a nonnegative cycle count and at most one edit")
    if control is not None and (not 0 <= control < len(ops) or
                                not ops[control].startswith(("c", "t", "s"))):
        raise ValueError("control edits apply at a toggle or count instruction")
    if hidden is not None and (not 0 <= hidden < len(ops) or
                               not ops[hidden].startswith(("c", "s"))):
        raise ValueError("hidden edits apply at a count instruction")
    if relay and (hidden is None or not 0 <= relay <= storage(ops[hidden])):
        raise ValueError("select a relay boundary within the specified storage operation")
    board = layout(resident, drive, ops, gates)
    k = len(gates)//4
    t = watch.ticks(k)+12
    j = board.drive-watch.width(k)-18
    windows = [(t, t+j, 12)]
    ports, controls, triples, totals = [0], {}, {}, {}
    flip = None
    stored = {}
    for i, op in enumerate(ops):
        if op.startswith(("c", "t", "s")):
            controls[i] = len(windows)
            windows.append((t, t+j-5, 1))
            if control == i:
                flip = t, t+j-5
            triples[i] = len(windows)
            windows.append((t+18, t+18+j-29, 14))
            if op.startswith("s"):
                stored[i] = [triples[i]]
                for k0 in range(1, storage(op)+1):
                    stored[i].append(len(windows))
                    windows.append((t+18+9*k0, t+18+j-29-7*k0, 14))
            if hidden == i:
                flip = t+18+9*relay, t+18+j-29+13-7*relay
        w, d = extent(decode(op))
        t, j = t+d, j-w
        if op.startswith(("c", "s")):
            totals[i] = len(windows)
            windows.append((t, t+j, 14))
        ports.append(len(windows))
        windows.append((t, t+j, 12))
    n = len(windows)
    for r in range(2*cycles+1):
        t = board.until+9*r
        windows.append((t, t+board.final-16*r, 12))
    engine, raw = sample(board.row, windows, backend, flip=flip)
    def readings(index):
        return {i: raw[r] for i, r in index.items()}
    return engine, Trace(board, [raw[i] for i in ports], readings(controls),
                         readings(triples), readings(totals),
                         {i: [raw[r] for r in marks] for i, marks in stored.items()}, raw[n:])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("resident", type=int, choices=(0, 1))
    parser.add_argument("drive", type=int, choices=(0, 1))
    parser.add_argument("ops", nargs="*", help="t0 t1 c0 c1 s0/n s1/n wait or a four-digit table")
    parser.add_argument("--gates", default="222")
    parser.add_argument("--cycles", type=int, default=4)
    parser.add_argument("--control", type=int, help="toggle the indicated instruction's control")
    parser.add_argument("--hidden", type=int, help="toggle ray 13 of the generated count record")
    parser.add_argument("--relay", type=int, default=0, help="relay boundary for --hidden")
    cfg = vars(parser.parse_args())
    engine, trace = replay(**cfg)
    board = trace.board
    print(engine, "fixed west period", PERIOD, "patch", board.row.start, "through", board.drive+7)
    print("initial pair", trace.ports[0])
    for i, op in enumerate(cfg["ops"]):
        print(i, op, "control", trace.controls.get(i, "-"), "generated", trace.triples.get(i, "-"),
              "output", trace.totals.get(i, trace.ports[i+1]))
        for k, mark in enumerate(trace.stored.get(i, [])):
            print("   relay", k, mark, "ray 13", mark[13])
    for r, p in enumerate(trace.returns):
        print(board.until+9*r, "transport", p)
