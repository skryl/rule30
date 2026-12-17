"""A fixed five-cell X test can still halt after the Y comparison.

The ordinary launch has two independent halves. There is no detector
verdict in the encoder. Diagnostic options alter only the requested cells.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_joint.compass_growth_counter_joint import FRONT, MACHINE as JOINT, Cursor
from research.compass_growth.counter_line.compass_growth_counter_line import encode as line
from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_rates.compass_growth_counter_rates import FLIP, KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


Y, X, DRAIN, BONUS, REFUND, STOP, GROW = 0, 26, 52, 65, 66, 67, 68
SHIFT = GROW-len(FRONT)


def machine():
    table = []
    for p in range(2):
        for r in range(13):
            table.append(("decY", X+13*(1-p)+r, DRAIN+r if p else STOP))
    for base in (Y, Y+13, DRAIN):
        for r in range(13):
            release = bit(25-55-11*r)
            table.append(("decX", base+2*r % 13,
                          STOP if release else (BONUS if base == DRAIN else REFUND)))
    table.extend((("incX", GROW), ("incY", GROW+12), ("halt",)))
    table.extend((op, *(q+SHIFT for q in nexts)) for op, *nexts in JOINT[len(FRONT):])
    return tuple(table)


MACHINE = machine()


def clock(i):
    return 22 << i


def closing(i):
    return 209*clock(i)+55


def deadline(i):
    return 209*clock(i)+26


def offset(x):
    return 6-143*(47*clock(x)+13)


def terminal(i):
    return 13+104*clock(i)


def history(ticks):
    """The first two boundary columns through ticks-1. Never read the terminal."""
    r = 13-ticks
    carry = 0
    near, far = bytearray(ticks), bytearray(ticks)
    for t in range(ticks):
        k = 12+r+40*t
        near[t], far[t] = carry, bit(k+1)
        if t+1 < ticks:
            carry ^= far[t] | bit(k+2)
    return int(near[::-1].translate(ASCII), 2), int(far[::-1].translate(ASCII), 2)


ASCII = bytes.maketrans(bytes((0, 1)), b"01")


def inverse(ticks, width):
    """Apply the lower inverse in temporal columns. Bit t is tick t.

    Column n at t equals its own value at t+1 XOR the OR of the two
    preceding columns at t. A suffix XOR gives all ticks together.
    """
    a, b = history(ticks)
    mask = (1 << ticks)-1
    shifts = [1 << k for k in range((ticks-1).bit_length())]
    data = bytearray(width)
    for n in range(1, width+1):
        v = a | b
        for d in shifts:
            v ^= v >> d
        pad = (48 >> (7-n) & 1) if n <= 7 else bit(25-n)
        if pad:
            v ^= mask
        data[-n] = 48+(v & 1)
        a, b = v, a
    return data.decode("ascii")


@lru_cache(maxsize=16)
def lower(x, lo):
    """Only X enters this computation. The literal at 13-T is always zero."""
    ticks = closing(x)
    r = 13-ticks
    prefix = inverse(ticks, r-lo)+"0" if lo <= r else ""
    return prefix+"".join(str(bit(12+j)) for j in range(max(r+1, lo), 0))


@lru_cache(maxsize=16)
def rail(y):
    blocks = [KEEP]*clock(0)
    for _ in range(y):
        blocks += [FLIP]+[KEEP]*(len(blocks)-1)
    return line(blocks, 0)


def encode(x, y, b, *, lo=None):
    """Full encoding by default. Optional lo omits only sites strictly below lo."""
    if min(x, y) < 0 or b not in (0, 1) or (lo is not None and lo > 0):
        raise ValueError("expected nonnegative amounts, a bit and nonpositive left bound")
    lo = offset(x) if lo is None else max(lo, offset(x))
    high = rail(y)
    left = "".join(str(bit(11+lo-j)) for j in range(143))
    medium = "".join(str(bit(12+j)) for j in range(6))
    return Row(lower(x, lo)+medium+high.data[:-1]+str(int(b)), lo, left)


@dataclass(frozen=True)
class Event:
    tick: int
    state: State
    pins: str
    written: str
    result: State
    altered: bool


@dataclass(frozen=True)
class Trial:
    backend: str
    first: int | None
    through: int
    events: tuple
    edits: tuple
    selector: int | None


def begin(x, y):
    if x < y:
        return Cursor(1, 1, 0, 8-572*(y-x), 8, 8), closing(x)+9
    return Cursor(0, 0, 0, 8-286, 8, 8), closing(x)+5


def read(c):
    q, x, y = c.read(8)
    return State(q+SHIFT, x, y)


def requests(x, y, legs):
    """Reserve both decisions and both detector times before observing any pin."""
    windows = [(closing(x), 6, 8)]
    for i in range(x+1):
        k = closing(i)
        windows.extend(((k-1, 10, 5), (k, 11, 3)))
        if i <= y:
            u = deadline(i)
            windows.extend(((u-1, 0, 3), (u-1, terminal(i)-4, 2), (u, 1, 1)))
            site, t = 13+105*clock(y)-clock(i), clock(i)
            windows.extend(((t, site-2, 3), (t+1, site-1, 1)))
    c, t = begin(x, y)
    while legs:
        windows.extend(((t, c.active-1, 3), (t+1, c.active+1-c.fast, 1)))
        sig = c.fast if c.active == 8 else 1-c.fast
        delay, c, idle = c.follow(8, sig, 1-sig)
        if idle is not None:
            windows.extend((t+k, idle+k, 1) for k in range(0, 8-idle+1, 143))
            legs -= 1
        t += delay
    through = max(t, closing(x)+26)
    alarms = [(i, -2, 4) for i in range(through+1)]
    return sorted(set(windows+alarms)), alarms, through


def observed(row, windows, edits, backend):
    if len(edits) < 2:
        return sample(row, windows, backend, flip=edits[0] if edits else None)
    # Keep the exact cone across the second intervention, with no relaunch.
    t, j = edits[1]
    early = [q for q in windows if q[0] <= t]
    late = [(u-t, k, w) for u, k, w in windows if u > t]
    lo = min(j, min(k-u for u, k, _ in late))
    hi = max(j+1, max(k+u+w for u, k, w in late))
    name, first = sample(row, early+[(t, lo, hi-lo)], backend, flip=edits[0])
    name2, last = sample(Row(first.pop(), lo), late, name, flip=(0, j))
    if name != name2:
        raise AssertionError(("backend changed", name, name2))
    return name, first+last


def replay(x, y, b, legs=0, backend="auto", *, flip_y=False, flip_x=False, full=False):
    if min(x, y, legs) < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative amounts, leg count and one bit")
    if flip_y and y > x:
        raise ValueError("the Y terminal is not reached by this program")
    windows, alarms, through = requests(x, y, legs)
    row = encode(x, y, b, lo=None if full else min(j-t for t, j, _ in windows))
    edits = []
    if flip_y:
        edits.append((clock(y), terminal(y)))
    if flip_x:
        edits.append((closing(x)-1, 12))
    name, raw = observed(row, windows, edits, backend)
    z = dict(zip(windows, raw))
    first = next((q[0] for q in alarms if z[q] == "0011"), None)
    events = []
    state = State(Y+13*b+2, x, y)
    selector = None

    def record(tick, pins, written, nxt, altered=False):
        nonlocal state
        if not altered and nxt != state.step(MACHINE):
            raise AssertionError(("instruction", tick, state, pins, written, nxt))
        events.append(Event(tick, state, pins, written, nxt, altered))
        state = nxt

    i = 0
    while True:
        r = state.pc % 13
        if state.pc < X:
            t = deadline(i)
            pins, shield, signal = z[t-1, 0, 3], z[t-1, terminal(i)-4, 2], z[t, 1, 1]
            if pins != "10"+str(1-int(signal)):
                raise AssertionError(("Y write", i, pins, signal))
            p = state.pc//13
            u, j = clock(i), 13+105*clock(y)-clock(i)
            control = z[u, j-2, 3]
            if int(control[-1]) != p:
                raise AssertionError(("selector", i, p, control))
            if signal == "1" or shield[0] == shield[1]:
                selector = int(control[-1]) ^ int(flip_y)
                if selector == int(signal):
                    raise AssertionError(("pulse", i, selector, pins))
                nxt = State(STOP if signal == "1" else DRAIN+r, state.x, 0)
                record(t-1, pins+":"+shield, signal, nxt, flip_y)
                if state.pc == STOP:
                    if flip_x:
                        raise ValueError("the upper alarm precedes the X terminal")
                    if first != t:
                        raise AssertionError(("upper alarm", first, t))
                    return Trial(name, first, through, tuple(events), tuple(edits), selector)
            else:
                q = int(z[u+1, j-1, 1])
                if control[:2] != "10" or p == q:
                    raise AssertionError(("toggle", i, control, q))
                record(t-1, pins+":"+shield, signal, State(X+13*q+r, state.x, state.y-1))

        t = closing(i)
        pins, w = z[t-1, 10, 5], z[t, 11, 3]
        altered = flip_x and i == x
        v = int(pins[2]) ^ int(altered)
        if pins not in ("11010", "01010", "01110") or w != str(1-int(pins[0]))+"0"+str(1-v):
            raise AssertionError(("X write", i, pins, w))
        drain = state.pc >= DRAIN
        if w[0] == "0":
            base = DRAIN if drain else state.pc-X-r
            nxt = State(base+2*r % 13, state.x-1, state.y)
        else:
            nxt = State((BONUS if drain else REFUND) if w[2] == "1" else STOP, 0, state.y)
        record(t-1, pins, w, nxt, altered)
        if w[0] == "1":
            break
        i += 1

    if z[t, 6, 8] != "0000110"+w[2]:
        raise AssertionError(("socket", z[t, 6, 8]))
    if state.pc == STOP:
        if first != t+26:
            raise AssertionError(("lower alarm", first, t+26))
        return Trial(name, first, through, tuple(events), tuple(edits), selector)
    if first is not None:
        raise AssertionError(("false alarm", first))
    c, u = begin(x, y)
    record(t, "", "", read(c))
    while legs:
        j = c.active
        pins = z[u, j-1, 3]
        l, sig, right = map(int, pins)
        w = int(z[u+1, j+1-c.fast, 1])
        live = l == 1 and right == sig if c.fast else right == 1
        if not live or w == sig or (sig == c.fast) != (j == 8) or read(c) != state:
            raise AssertionError(("growth", u, state, pins, w))
        delay, nxt, idle = c.follow(8, sig, w)
        record(u, pins, str(w), read(nxt))
        if idle is not None:
            for k in range(0, 8-idle+1, 143):
                if (int(z[u+k, idle+k, 1]) == c.fast) != (idle+k == 8):
                    raise AssertionError(("return", u+k, idle+k))
            legs -= 1
        c, u = nxt, u+delay
    return Trial(name, first, through, tuple(events), tuple(edits), selector)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--bit", type=int, default=0, choices=(0, 1))
    parser.add_argument("--legs", type=int, default=0)
    parser.add_argument("--flip-y", action="store_true", help="toggle the computed Y terminal")
    parser.add_argument("--flip-x", action="store_true", help="toggle site 12 at X zero")
    parser.add_argument("--full", action="store_true", help="build the entire lower patch")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    trial = replay(args.x, args.y, args.bit, args.legs, args.backend,
                   flip_y=args.flip_y, flip_x=args.flip_x, full=args.full)
    for event in trial.events:
        if event.state.pc < GROW:
            print(event.tick, event.state, event.pins, event.written, "next", event.result)
    print("edits", trial.edits, "first 0011", trial.first, "checked through", trial.through)
