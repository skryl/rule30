"""Rearmed Queue jobs, a period-101 exit and a single-cell temporal detector."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import bits
from research.hidden_tile.ash.hidden_tile_ash import PERIOD, _put
from research.hidden_tile.cedar.hidden_tile_cedar import _stage, profile
from research.hidden_tile.spruce.hidden_tile_spruce import band
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two.five_rearm.two_five_rearm import Command, PATCH, compile_program
from research.watch_head.fork.watch_head_fork import undo

STATION = -8720
BODY = 21664
DRIVE = Command(1, 598, 0)
PROBE = DRIVE.pin-23
LEFT = "".join(str(stock(-1-i-95)) for i in range(101))
GAPS = (44, 46, 48)


def anchor(k):
    return PERIOD*k+12967


def length(n):
    t = anchor(n)
    lo = 8800+7*t
    return lo+(100-10*t-lo) % 101


def delay(n):
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected a nonnegative delay")
    return ("01",)*n+("10",)


def script(word):
    pairs = (("10", "10" if b == "0" else "01") for b in binary(word))
    return tuple(c for pair in pairs for c in pair)+("10", "01", "01")


def _wave(b, size):
    header = "".join(str(1-b if t in GAPS else (0x100796a68c395c >> t) & 1)
                     for t in range(53))
    cycle = "".join(str(stock(PROBE-t, 15+t)) for t in range(53, 154))
    return (header+cycle*(1+size//101))[:size]


PART = _wave(1, 45+31291)[45:]


def found(column):
    """All exact matches, allowing overlaps and using no phase or horizon."""
    i = column.find(PART)
    while i >= 0:
        yield i
        i = column.find(PART, i+1)


def _stock(width):
    start = DRIVE.pin-width
    cycle = "".join(str(stock(start+i, 15)) for i in range(101))
    return (cycle*(1+width//101))[:width-82] + f"{PATCH:082b}"[::-1]


@lru_cache(maxsize=8)
def lower(cards, width, backend="auto", recurrent=False):
    if not cards or any(c not in {"00", "01", "10", "11"} for c in cards):
        raise ValueError("expected one or more two-bit cards")
    terminal = width - PERIOD*(len(cards)-1) - BODY
    if not 82 <= terminal:
        raise ValueError("insufficient terminal material")
    data = "" if recurrent else _stock(terminal)
    for i, card in enumerate(reversed(cards)):
        if i or recurrent:
            data = compile_program([DRIVE], data, backend)
        data = _put(_put(data, 0, backend), 1, backend)
        data = _stage(data, 0)[3*12958:]
        data = undo(7, data, "0003030", backend)+bits(card)
    if len(data) != width:
        raise AssertionError(("wrong physical span", len(data), width))
    return data


def install(cards, selector=0, backend="auto"):
    """The complete finite patch, including the alignment of the western period."""
    n = len(cards)-1
    if selector not in (0, 1):
        raise ValueError("expected a binary selector")
    a = length(n)
    data = lower(tuple(cards), a, backend)
    return Row(data+str(int(selector))+"1", -a, left=LEFT)


def prefix(cards, selector=0, backend="auto", recurrent=False):
    """Only the data reaching the sensor through len(cards) full periods."""
    if selector not in (0, 1):
        raise ValueError("expected a binary selector")
    width = PERIOD*len(cards)-STATION
    # An extra identity card gives an exact suffix of an infinite menu.
    seq = tuple(cards)+(("01",) if recurrent else ())
    extent = PERIOD*len(seq) if recurrent else width
    data = lower(seq, extent, backend, recurrent)
    return Row(data[-width:]+str(int(selector))+"1", -width)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    selectors: str
    writers: str
    returns: str
    flips: tuple[tuple[int, int], ...]
    hits: tuple[int, ...]
    triples: tuple[int, ...]


def replay(cards, selector=0, backend="auto", veto=None, full=False, recurrent=False):
    """One unbroken Rule 30 cone, including the entire sampled sensor column."""
    if full and recurrent:
        raise ValueError("the full installation here uses the terminal marker")
    if veto is not None and (not 0 <= veto[0] < len(cards) or veto[1] not in ("writer", "child")):
        raise ValueError("expected a writer or child index in the replay")
    row = install(cards, selector, backend) if full else prefix(cards, selector, backend, recurrent)
    if full and not row.data.endswith(prefix(cards, selector, backend).data):
        raise AssertionError("truncated and complete installations disagree")
    s = int(selector)
    windows, expected, flips = [], [], ()
    selectors, writers, returns = "", "", ""
    for i, card in enumerate(cards):
        p = PERIOD*i
        selectors += str(s)
        windows += [(p, -14, 15), (p, 1, 1)]
        expected += [bits(card)+str(s), "1"]
        b = int(card[s])
        writers += str(b)
        t, h = p+8642, -8696
        windows += [(p+7, -7, 1), (t, h, 4340), (t, h+730, 12), (t, h+738, 1), (t+1, h+743, 1)]
        expected += [str(b), profile(b), band(5+2*b, 6), str(b), "1"]
        if veto is not None and veto[0] == i:
            if not b:
                raise ValueError("select an occupied writer and generated child")
            flips = ((t, h+738) if veto[1] == "writer" else (t+98, h+831),)
        if not b:
            windows += [(t+6, h+736, 12), (t+7, h+749, 1)]
            expected += [band(8, 6), "1"]
        if b and veto != (i, "writer"):
            windows.append((t+98, h+821, 19))
            expected.append(band(56, 9))
        windows.append((t+98, h+831, 1))
        expected.append(str(int(b and veto != (i, "writer"))))
        s = int(b and (veto is None or veto[0] != i))
        returns += str(s)
        windows += [(p+12965, -8695, 1), (p+12967, -8697, 2)]
        expected += [str(s), str(1-s)+"1"]
    end = PERIOD*len(cards)
    name, values = sample(row, windows, backend, flips=flips)
    for w, want, obs in zip(windows, expected, values, strict=True):
        if obs != want:
            u = next(m for m, (a, b) in enumerate(zip(want, obs)) if a != b)
            raise AssertionError(("incorrect physical bit", w, w[1]+u, want[u], obs[u]))
    _, raw = sample(row, ((t, STATION, 1) for t in range(end)), name, flips=flips)
    column = "".join(raw)
    for i, b in enumerate(returns):
        size = end-anchor(i) if i == len(cards)-1 and not recurrent else 121715
        if column[anchor(i):anchor(i)+size] != _wave(int(b), size):
            raise AssertionError(("wrong local oscillator", i))
    hits = tuple(found(column))
    if hits != tuple(anchor(i)+45 for i, b in enumerate(returns) if b == "1"):
        raise AssertionError(("unexpected detection", hits))
    triples = tuple(t for t in hits if t+PERIOD in hits and t+2*PERIOD in hits)
    return Result(name, len(row.data), selectors, writers, returns, flips, hits, triples)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--delay", type=int)
    group.add_argument("--word")
    p.add_argument("--selector", type=int, default=0)
    p.add_argument("--full", action="store_true")
    p.add_argument("--recurrent", action="store_true")
    p.add_argument("--veto", nargs=2, metavar=("INDEX", "CONTACT"))
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    cards = script(args.word) if args.word is not None else delay(args.delay)
    change = (int(args.veto[0]), args.veto[1]) if args.veto else None
    print(replay(cards, args.selector, args.backend, change, args.full, args.recurrent))
