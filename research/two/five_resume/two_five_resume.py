"""Timing-dependent guarded continuation of a signed Compass countdown."""

from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import LEFT
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.geometric.double_tape_geometric import PERIOD, initial17
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row, binary
from research.two.five_arrival.two_five_arrival import _border, control, size
from research.two.five_rearm.two_five_rearm import launch
from research.two.five_velocity.two_five_velocity import _load, _trace
from research.watch_head.fork.watch_head_fork import undo


def scale(w):
    _natural(w)
    return 4**(w//3)*2**(w % 3)


def _bits(x, w):
    return f"{x:0{w}b}"[::-1]


@lru_cache(maxsize=1)
def _header_trace():
    word = initial17(3, 0)
    result = []
    high = _border(201+11*58)
    for t in range(5910):
        result.append(str(word & 3))
        word |= int(high[t % 101]) << 17
        word = (word ^ (word >> 1 | word >> 2)) & 131071
    assert word == (912782 & 131071)
    return "".join(result)


def _lower(target, ticks, border, backend):
    return undo(ticks, target, border, backend) if target else ""


def _seat(b, low, backend):
    top = control(b, 0, backend)
    return _lower(low, 680, _trace(packed(top), 680), backend)+top


def _direct(n, tape):
    c = size(n)
    high = _stock(0, 202*c-5)+"10001" if c else f"{LEFT:031b}"[::-1]
    return Row(tape+high, -len(tape))


def residue(n, d, backend="auto"):
    """Measure the register adjacent to the signed gate at every opening and closing."""
    _natural(n, d)
    if d >= 4:
        raise ValueError("expected a base-four digit")
    tape = _seat(1, f"{d:02b}", backend)
    windows = []
    for i in range(n+1):
        for t in [680+PERIOD*i, 6602+PERIOD*i]:
            windows.append((t, t-7569, 2))
    _, raw = sample(_direct(n, tape), windows, backend)
    return tuple((int(a, 2), int(b, 2)) for a, b in zip(raw[::2], raw[1::2], strict=True))


def receiver(inv, target="", backend="auto"):
    """Common lower tape for both profiles. No magnitude or delay is an argument."""
    binary(target)
    if inv not in (0, 1):
        raise ValueError("expected one polarity bit")
    d = 3-int(inv)
    start = d+((912782 & 131071) << 2)+(1 << 21)
    at_strike = _lower(target, 14, _trace(start, 14), backend)+_bits(d, 2)
    return _seat(3, undo(5910, at_strike, _header_trace(), backend), backend)


def _plan(n, inv, target, backend):
    c = size(n)
    if not c:
        raise ValueError("expected a nonzero growth limit")
    ray = -940*c
    lower = receiver(inv, target, backend)
    card = undo(820*c, lower, _border(ray), backend)+_stock(ray, -ray-13)
    return _load(card, backend)


@dataclass(frozen=True)
class Signal:
    tick: int
    site: int
    after: int
    flag: int
    guard: int
    tape: str


def _signal(tick, site, before, raw):
    return Signal(tick, site, int(before, 2), int(raw[-2]), int(raw[-1]), raw[:-2])


def replay(n, inv=0, target="", backend="auto"):
    """Read the signed result and the actual guarded output for a direct Compass record."""
    if n % scale(len(target)+2):
        raise ValueError("countdown length does not meet the uniform restoration bound")
    tape = receiver(inv, target, backend)
    t = 6604+PERIOD*n
    j = t-7569
    windows = [(t-2, j, 2), (t, j-len(target), len(target)+2)]
    _, raw = sample(_direct(n, tape), windows, backend)
    return _signal(t, j, *raw)


def branch(q, inv=0, target="", k=0, backend="auto"):
    """Read both potential release dates, taking the first one with a signed hit."""
    _natural(k)
    n = scale(len(target)+2)*(k+1)
    x = launch(_plan(n, inv, target, backend), q)
    windows = []
    for i in (0, n):
        t = 122+472320*n+PERIOD*i
        j = t-len(x.data)+2+len(target)
        windows.extend([(t-13, j+5, 1), (t-2, j, 2), (t, j-len(target), len(target)+2)])
    _, raw = sample(x, windows, backend)
    i = 0 if raw[0] == "1" else 3
    assert raw[i] == "1"
    t, j, _ = windows[i+2]
    return _signal(t, j+len(target), *raw[i+1:i+3])
