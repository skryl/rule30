"""Distinguish phase commands and detect empty queues at the western Holly sensor."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, SENSOR, positions
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ROTATE, compile_turn
from research.general.orbits.orbits import sample
from research.tag_relay.head.tag_relay_head import ADMIT, PERIOD, PIN, active, mode, old, seed, source
from research.tag_relay.stock.tag_relay_stock import assemble

START = -68568
WIDTH = 68086
LENGTH = 67719
OFFSET = 52118
TARGET = 9


def command(u):
    """Controller names in TagRelayHeadStreamRead.lean."""
    if u not in range(15):
        raise ValueError("expected a control code in 0..14")
    if u < 12:
        return active(u)
    if u == 12:
        return compile_turn(ROTATE)
    return old(u-13)


def program(free, turns):
    """No incoming packet state is supplied to the controller."""
    if turns < 1:
        raise ValueError("expected at least one turn")
    ds = seed("000", free)[3:]
    prefix = (12,)*3 + tuple(13+int(b) for b in ds)
    return prefix[:turns] + tuple(mode(i) for i in range(turns-len(prefix)))


def _run(cards, i, backend, flip=None):
    """A finite continuation suffices for every reported sample."""
    row = assemble(cards, i, backend, full=False)
    windows = []
    for k in range(len(cards)):
        t = PERIOD*k
        windows.append((t+ANCHOR, START, WIDTH))
        windows.append((t+ADMIT, PIN, 1))
    stop = (len(cards)-1)*PERIOD+ANCHOR+LENGTH
    windows.extend((t, SENSOR, 1) for t in range(stop))
    windows.sort(key=lambda w: w[0])
    _, ss = sample(row, windows, backend, flip=flip)
    panels, digits, column = [], [], []
    for w, bits in zip(windows, ss):
        (panels if w[1] == START else digits if w[1] == PIN else column).append(bits)
    return tuple(panels), "".join(digits), "".join(column)


@lru_cache(maxsize=30)
def reference(u, backend="auto"):
    p, _, c = _run((command(u),), 4, backend)
    return p[0], c[ANCHOR:]


def dictionary(backend="auto"):
    """The two 15601-sample words identifying each turn."""
    spatial, temporal = {}, {}
    for u in range(15):
        p, c = reference(u, backend)
        spatial[p[:LENGTH-OFFSET]] = temporal[c[OFFSET:]] = u
    if len(spatial) != 15 or len(temporal) != 15:
        raise AssertionError("indistinguishable instructions")
    return spatial, temporal


def first_interval(words):
    """A small distinguishing interval for this finite dictionary only."""
    words = tuple(words)
    for length in range(4, 17):
        for k in range(len(words[0])-length+1):
            if len({w[k:k+length] for w in words}) == len(words):
                return k, length
    raise ValueError("no distinguishing interval of length at most 16")


@dataclass(frozen=True)
class Readings:
    names: tuple[int, ...]
    heads: str
    fires: tuple[int, ...]
    sensor: str


def measure(cards, initial, backend="auto", flip=None):
    """Decode a raw Rule 30 prefix using only fixed sample words."""
    panels, heads, column = _run(cards, initial, backend, flip)
    spatial, temporal = dictionary(backend)
    p, c = reference(TARGET, backend)
    names = []
    sites = []
    for k, panel in enumerate(panels):
        t = k*PERIOD+ANCHOR
        u = temporal[column[t+OFFSET:t+LENGTH]]
        if spatial[panel[:LENGTH-OFFSET]] != u:
            raise AssertionError(("control disagreement", k))
        names.append(u)
        if panel == p:
            sites.append(t)
    fires = tuple(positions(column, c))
    if tuple(sites) != fires:
        raise AssertionError(("column disagreement", sites, fires))
    return Readings(tuple(names), heads, fires, column)


def replay(abc, free="", extra=0, *, flip=None, backend="auto"):
    """Check all observed instructions, true heads and alarm windows."""
    start = len(seed(abc, free))
    turns = start+13+extra
    codes = program(free, turns)
    expected = source(abc, free, extra, flip=flip)
    change = None if flip is None else (PERIOD*flip+ADMIT, PIN)
    out = measure(tuple(map(command, codes)), int(abc, 2)^4, backend, change)
    if out.names != codes:
        raise AssertionError(("command mismatch", out.names, codes))
    # The sample at the edited tick is taken immediately before the change.
    if out.heads != "".join((w+"0")[0] for w in expected[:-1]):
        raise AssertionError("head mismatch")
    fires = tuple(k*PERIOD+ANCHOR for k in range(start+9, turns, 6) if not expected[k])
    if fires != out.fires:
        raise AssertionError(("alarm mismatch", out.fires, fires))
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("abc", nargs="?")
    parser.add_argument("free", nargs="?", default="")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    sp, tm = dictionary()
    for words, base in ((sp, START), (tm, ANCHOR+OFFSET)):
        k, width = first_interval(words)
        print(base+k, width, [w[k:k+width] for w in words])
    if args.abc:
        r = replay(args.abc, args.free, args.extra, flip=args.flip)
        print("heads", r.heads)
        print("controls", r.names)
        print("alarm starts", r.fires)
