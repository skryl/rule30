"""A reloading conditional Rule 30 adder and its two-counter trace."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.orbit.double_relay_orbit import _advance, _schedule
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

STOCK = 0xEBC93
COMMAND = 256
PAIR = 512


class Observation(NamedTuple):
    tick: int
    pc: str
    x: int
    y: int


class Contact(NamedTuple):
    control: int
    opening: int
    closing: int
    active: int
    branch: int


def _natural(n):
    return isinstance(n, int) and n >= 0


def _check(q, y):
    if not _natural(q) or q > 1 or not _natural(y):
        raise ValueError("need X in {0,1} and a natural Y")


def line(q, y):
    """Literal X and low Y bits. The separate western edge stores Y // 4."""
    _check(q, y)
    word = 4*(STOCK+8*q)+2*(y & 1)+(y >> 1 & 1)
    west = 4096*(y//4)+3
    return Row("1"+"0"*(west-3)+f"{word:b}"[::-1], -west)


def start(q, y):
    """All-precision tap encoding from one finite stock, with blank tails."""
    _check(q, y)
    ticks = PAIR*y+COMMAND*q
    raw = _advance(STOCK << (2*ticks), ticks)
    return Row(f"{raw:b}"[::-1], -2*ticks)


def _bit(x, j):
    return x >> j & 1


def contact(x, j, side):
    """Verify one physical signed operation. j addresses A in a packed cone."""
    if not _natural(x) or not _natural(j) or j < 2 or side not in (0, 1):
        raise ValueError("need a packed cone through two rays west of A")
    q = _bit(x, j+3+side)
    label = 19+8*q if side else 9+4*q
    if x >> (j+1) & ((1 << (4+side))-1) != label:
        raise ValueError("missing signal")
    a = _bit(x, j)
    u = _advance(x, 2*side)
    out = _advance(x, 3-side)
    b = _bit(u, j-1)
    guard = _bit(u, j+1)
    enable = _bit(u, j+2) | _bit(u, j+3)
    if not guard or enable != q:
        raise AssertionError("unarmed conditional gate")
    dest = _advance(u, 2)
    flip = _advance(u ^ (1 << j), 2)
    change = _bit(dest ^ u, j-1)
    if change != (_bit(u, j) & q) or _bit(flip ^ dest, j-1) != q:
        raise AssertionError("lost controlled write")
    opening = a+2*b
    closing = _bit(out, j)+2*_bit(dest, j-1)
    if closing != (opening+(1-2*side)*q) % 4:
        raise AssertionError("wrong signed operation")
    before = x if side else _advance(x, 1)
    branch = _bit(before ^ _advance(x, 3+side), j-1-side)
    if branch != a ^ (1-side) ^ q:
        raise AssertionError("bad secondary response")
    return Contact(q, opening, closing, change, branch)


@lru_cache(maxsize=12)
def _calibrate(width, delay):
    if not _natural(width) or width < 1:
        raise ValueError("need a positive precision")
    states, halo, distances = _schedule(STOCK, PAIR, width, 1 << (width-1))
    shifted = tuple(_advance(x, delay) for x in states)
    return shifted, halo, distances


def taps(width):
    return _calibrate(width, 0)[2]


def _measure(x, halo, q, middle, width):
    states, offset, distances = _calibrate(width, COMMAND*q+middle)
    y = 0
    for i, d in enumerate(distances):
        if _bit(states[y], offset-d) != _bit(x, halo-d):
            y += 1 << i
    return y


def _readout(tick, data, halo, width):
    x = int(data[::-1], 2)
    middle = 1-_bit(x, halo)
    q = 1-_bit(x, halo+1) if middle else _bit(x, halo+3)
    a = _bit(x, halo-1) ^ middle
    b = _bit(x, halo-2) ^ middle
    if width is None:
        edge = halo-((x & -x).bit_length()-1)
        m = edge//PAIR
        base = m//2+(m % 2)*(1-q)
        y = base+(a+2*b-base) % 4
    else:
        y = _measure(x, halo, q, middle, width)
        if (y ^ (a+2*b)) & ((1 << min(width, 2))-1):
            raise AssertionError("tap readout disagrees with the two raw cells")
    return (Observation(tick, "addY" if q else "reset", 0, y) if middle else
            Observation(tick, "test", q, y))


def location(cycle, name):
    """The monitoring interface uses physical sites, not ray coordinates."""
    if not _natural(cycle) or name not in ("control", "low", "high"):
        raise ValueError("choose a natural cycle and control, low or high")
    date, ray = {"control": (0, 3), "low": (2, -1), "high": (4, -2)}[name]
    tick = PAIR*cycle+date
    return tick, tick+ray


def trace(q, y, steps=8, *, width=None, edit=None, backend="auto"):
    """Observe instructions 0 through steps on one exact Rule 30 cone.

    With width, use the canonical row and only the chosen dyadic taps for Y.
    Without it, use the independent marker row and read all of Y. A diagnostic
    edit=(cycle, name) happens immediately after sampling its tick.
    """
    _check(q, y)
    if not _natural(steps):
        raise ValueError("need a natural step count")
    if edit is not None and width is not None:
        raise ValueError("one-site interventions use the independent marker row")
    flip = None if edit is None else location(*edit)
    ticks = [COMMAND*(i//2)+i%2 for i in range(steps+1)]
    if flip is not None and flip[0] >= ticks[-1]:
        raise ValueError("no observation follows the edit")
    if width is None:
        row = line(q, y)
        halo = -row.start+2*ticks[-1]
    else:
        halo = max(2, taps(width)[-1])
        row = start(q, y)
    windows = [(t, t-halo, halo+20) for t in ticks]
    _, data = sample(row, windows, backend=backend, flip=flip)
    return tuple(_readout(t, s, halo, width) for t, s in zip(ticks, data))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--width", type=int)
    parser.add_argument("--edit", choices=("control", "low", "high"))
    parser.add_argument("--cycle", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        results = trace(args.q, args.y, args.steps, width=args.width,
                        edit=(args.cycle, args.edit) if args.edit else None,
                        backend=args.backend)
        if args.width:
            print("Tap distances", taps(args.width))
        for result in results:
            print(*result)
    except ValueError as exc:
        parser.error(str(exc))
