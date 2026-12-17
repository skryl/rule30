"""Two-cell C6 input and terminal detection over one pair of Rule 30 exteriors."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_serial.hidden_tile_holly_serial import FINAL, START, WEST, WORD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, VERTICAL, positions
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ADMIT, PIN
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.tag_relay.stock.tag_relay_stock import PERIOD, Trace, _strip
from research.tag_relay.veto.tag_relay_veto import program, seed, source

LAUNCH = (327684, 327684, 327684, 389105, 327684, 327684)
DELAY = 78


def parse(w):
    """Read the literal family a1000, b0100 separated by whole empty blocks."""
    pos = binary(w).find("1", 15)
    if len(w) < 25 or pos == -1:
        raise ValueError("missing highlighted blocks")
    r = (pos-15)//5
    s = len(w)//5-5-r
    bits = w[15+5*r]+w[-5]
    if w != seed(bits, r, s):
        raise ValueError("invalid QueueVeto tape")
    return r, s, bits


def date(turns):
    return DELAY+ANCHOR+PERIOD*turns


def left(turns):
    t = date(turns)
    return -963+10*t-101*(t//5)


@lru_cache(maxsize=3)
def _west(cards, backend, full):
    """Prepend six commands, independent of both input bits."""
    y = _strip(cards, backend, full)
    if not full:
        return load(LAUNCH, y, backend)
    width = 36-left(len(cards))
    extra = width+101-19*len(LAUNCH)-len(y)
    stock = (WEST*((extra+100)//101))[:extra][::-1]
    z = load(LAUNCH, stock+y, backend)
    if len(z) != width+101 or z[:101] != WEST[::-1]:
        raise AssertionError("incorrect western stock phase")
    return z[101:]


def _face(cards, bits, backend, full):
    west = _west(cards, backend, full)
    raw = 1400+int(bits[0])+4*int(bits[1])
    return Row(west+word(raw, 11), 36-len(west), WEST, "0")


def board(w, extra=0, *, full=True, backend="auto"):
    """Compile the original tape without evaluating any tag transition.

    full=False emits only the part needed by replay for its finite samples.
    """
    if extra < 0:
        raise ValueError("negative renewal count")
    r, s, bits = parse(w)
    cards = program(r, s, max(1, extra))[:len(w)+5+extra]
    return _face(cards, bits, backend, full)


def _observe(row, n, backend="auto", *, flip=None):
    """Sample every start on one vertical column and both spatial panels."""
    end = date(n)
    stop = end+len(WORD)+202
    windows = [(t, SENSOR, 1) for t in range(stop)]
    for k in range(n+1):
        t = DELAY+PERIOD*k
        windows.extend(((t, 0, 11), (t+ANCHOR, START, len(FINAL))))
        if k < n:
            windows.append((t+ADMIT, PIN, 1))
    windows.sort(key=lambda win: win[0])
    edit = None if flip is None else (DELAY+PERIOD*flip+ADMIT, PIN)
    name, samples = sample(row, windows, backend, flip=edit)
    column = "".join(v for win, v in zip(windows, samples) if win[1] == SENSOR)
    rest = [v for win, v in zip(windows, samples) if win[1] != SENSOR]
    states = []
    for k, (cells, panel) in enumerate(zip(rest[::3], rest[1::3])):
        i = int(cells[4]+cells[6:8], 2)
        if not cells.startswith(packet(i)):
            raise AssertionError(("bad packet", k, cells))
        if panel.endswith(SPATIAL) != (i == 4) or int(column[DELAY+PERIOD*k+MARK]) == (i == 4):
            raise AssertionError(("short detector", k))
        if (panel == FINAL) != (k == n and i == 4):
            raise AssertionError(("long detector", k))
        states.append(i)
    marks = tuple(positions(column, VERTICAL))
    alarms = tuple(positions(column, WORD))
    if marks != tuple(date(k) for k, i in enumerate(states) if i == 4):
        raise AssertionError(("vertical marks", marks))
    if alarms != ((end,) if states[-1] == 4 else ()):
        raise AssertionError(("terminal", alarms))
    if column[end+327:-101] != column[end+428:]:
        raise AssertionError("missing period-101 recovery")
    return Trace(name, tuple(states), tuple(rest[2::3]), column, marks, alarms)


def replay(w, extra=0, *, flip=None, full=False, backend="auto"):
    """Check a single physical run, with an optional x=1184 edit after sampling."""
    r, s, bits = parse(w)
    n = len(w)+5+extra
    if flip is not None and flip not in range(n):
        raise ValueError("edit must occur before the last return")
    tapes, expected = source(bits, r, s, extra+1, flip=flip)
    row = board(w, extra, full=full, backend=backend)
    trace = _observe(row, n, backend, flip=flip)
    if trace.readings != tuple((t+"0")[0] for t in tapes[:n]):
        raise AssertionError(("heads", trace.readings, tapes))
    if tuple(i == 4 for i in trace.states) != expected:
        raise AssertionError(("bad report", trace.states, expected))
    return trace


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", help="uncompressed QueueVeto input")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    z = replay(args.tape, args.extra, flip=args.flip, full=args.full)
    print("heads", "".join(z.readings))
    print("registers", "".join(map(str, z.states)))
    print("marks", z.marks)
    print("terminal", z.alarms)
