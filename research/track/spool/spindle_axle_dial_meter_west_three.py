"""Raw Rule 30 replay of the period-three sign-selected storage circuit."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.overview.hidden_tile import _BACK
from research.track.spool import spindle_axle_dial as dial
from research.track.spool import spindle_axle_dial_meter_guard as guard
from research.track.spool.spindle_axle_dial_meter_cycle import bits, rays, SEAM
from research.track.spool.spindle_axle_dial_meter_fold import MASK
from research.track.spool.spindle_axle_dial_meter_west import SENSE, _under
from research.transit.west.transit_west import PUT, GATES

WALL = 0xD1B2B8B53
OPENING = (PUT[0]+GATES[12])*69
# Index is the requested 4H+2U+Q. The other controller input arrives at run time.
PRESETS = (
    "013332333320113001333233332011301332123311020113012330002212011313333233222103230123300022120113213002000100102312",
    "012221102210323013333233222103231322211102011300012331113120113001222110221032300122201113320113200333001221011312",
    "012221023121032313333233332011300133323322210323013332333320113013321223122103230122211102011300302002032302331122",
    "012221110201130001222102312103231332122312210323132221110201130001222110221032300123300022120113320211113132313012",
    "013332332221032313222110221032300122201113320113012220111332011313222111020113001322211102011300013021212330111122",
    "012221102210323013333233332011300133323322210323133332333320113001222110221032300122201113320113110202101322312312",
    "012221110201130013321233110201131333323333201130013332333320113001222110221032301333323322210323031122221020331122",
    "012221102210323013222110221032301333323322210323012221023121032313222111020113001332132231103230230030301230223012",
)


class Board(NamedTuple):
    row: Row
    source: tuple[int, int]
    time: int
    through: int | None


class Trace(NamedTuple):
    engine: str
    mark: int
    pin: int
    commands: tuple[tuple[int, int, int, int], ...]
    signs: tuple[int, ...]
    values: tuple[int, ...]


def wall(left, size):
    pattern = "".join(str((WALL >> (i % 36)) & 1) for i in range(left, left+36))
    return (pattern * (size//36 + 1))[:size]


def tape(commands, width):
    """Reverse the finite command prefix eight rays at a time.

    The rightmost cell is the low bit. After each reversed step, insert
    the incoming pair at the front and discard the last two unused bits.
    """
    size = min(width, 36*len(commands)+1)
    padded = 8*((size+7)//8)
    word = wall(1-padded, padded)
    cells = bytearray(int(word[j-8:j], 2) for j in range(padded, 0, -8))
    for pulse in reversed(commands):
        pair = int(pulse)
        carry = ((pair & 1) << 1) | (pair >> 1)
        for j, cell in enumerate(cells):
            new, pair = _BACK[pair][cell]
            cells[j] = ((new << 2) & 255) | carry
            carry = new >> 6
    return wall(1-width-12*len(commands), width-size) + "".join(f"{c:08b}" for c in reversed(cells))[-size:]


@lru_cache(maxsize=3)
def _station(time, initial, width):
    commands = OPENING + PRESETS[initial]
    y = tape(commands, width) + "0"*14
    y = _under(y, 42, guard._pairs(0x354AB28B4CD, 0xD4AAB4CCAA, 42))
    y = _under(y+bits(guard.SEED, 49), 102,
               guard._pairs(0x9A59EAA6154B51A2F3E52D2A, 0x55651AE51ACCD1530A152B3F, 96))
    return _under(y+bits(MASK, 120), time-144, guard._pairs(*rays(SEAM, 12, 12), 12))


def layout(word, payload, initial=0, *, ordinal=0, pos=0, scale=1, crop=None):
    """Compile the entire board or just the cone through visit crop."""
    if scale < 1 or initial not in range(8):
        raise ValueError("expected positive scale and initial value in 0..7")
    if crop is not None and crop < 0:
        raise ValueError("negative horizon")
    source = dial.layout(word, payload, [], ordinal, pos)
    nominal = source.begin+(1752+3456*scale)*len(SENSE)+1080
    guards = nominal//110+2
    time = nominal+216*guards+144
    assert time % 3 == 0
    width = 36*(time+1218)+1 if crop is None else 2*(5628+3*crop)+16
    y = _station(time, initial, width)
    start = 208-2*time-24-len(y)
    assert start == 1-width-2*time
    bank = "".join(guard.record(*e, scale) for e in reversed(SENSE))
    data = (y+bits(SEAM, 24)+dial.commands("A")*guards+
            dial.commands("BPBMB")+bank+source.row.data[346:])
    tick, site = source.mark
    mark = tick, site-source.row.start+start+len(data)-len(source.row.data)
    return Board(Row(data, start, wall(start-36, 36)[::-1]), mark, time, crop)


def observe(board, *, last=8, flip=None, backend="auto"):
    """Sample actual physical cells, without a decode feeding later commands.

    Commands are rays 23, 79, 129 and 135. The last two are the high digit
    for comparison and accumulation mode, respectively. Values combine
    the three raw rays 23, 211 and 1720. A flip runs one distinct experiment
    and affects samples strictly after its tick.
    """
    if last < 0 or (board.through is not None and last > board.through):
        raise ValueError("requested visit outside the retained cone")
    n = board.time
    start = n+1620
    base = start+4008
    edit = {None: None, "source": board.source, "selector": (start, 79-start),
            "carry": (start, 135-start), "stored": (base, 1720-base)}[flip]
    queries = [(*board.source, 1), (n, 15-n, 1)]
    for t in range(start, start+3*last+1, 3):
        queries.extend((t, i-t, 1) for i in (23, 79, 129, 135))
    for t in range(base, base+3*last+1, 3):
        queries.extend((t, i-t, 1) for i in (79, 23, 211, 1720))
    if board.through is not None:
        assert min(i-t for t, i, _ in queries) >= board.row.start
    engine, values = sample(board.row, queries, backend=backend, flip=edit)
    cells = tuple(map(int, values[2:]))
    groups = tuple(cells[j:j+4] for j in range(0, len(cells), 4))
    commands, output = groups[:last+1], groups[last+1:]
    signs = tuple(r[0] for r in output)
    counts = tuple(q+2*u+4*h for _, q, u, h in output)
    return Trace(engine, int(values[0]), int(values[1]), commands, signs, counts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("--initial", type=int, choices=range(8), default=0)
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    parser.add_argument("--scale", type=int, default=1)
    parser.add_argument("--last", type=int, default=8)
    parser.add_argument("--crop", action="store_true", help="only retain the needed cone")
    parser.add_argument("--flip", choices=["source", "selector", "carry", "stored"])
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.initial, ordinal=args.ordinal, pos=args.pos,
               scale=args.scale, crop=args.last if args.crop else None)
    print("source", x.source, "input", x.time, "commands", x.time+1620, "storage", x.time+5628)
    print(observe(x, last=args.last, flip=args.flip))
