"""The computed Y selector controls a real pulse racing against X.

Every unit of Y contributes one identical block. The launch contains no
comparison result or precomputed parity. The ordinary verdict is read at
the stationary 0011 detector. A separate diagnostic toggles only the
computed control cell at a chosen Y test.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_joint.compass_growth_counter_joint import FRONT, MACHINE as JOINT, Cursor
from research.compass_growth.counter_line.compass_growth_counter_line import encode as line
from research.compass_growth.counter_race.compass_growth_counter_race import bit, lower, start
from research.compass_growth.counter_race_series.compass_growth_counter_race_series import cropped
from research.compass_growth.counter_rates.compass_growth_counter_rates import FLIP, KEEP
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


SHIFT = len(FRONT)-7
MACHINE = (("decY", 3, 6), ("decY", 2, 4), ("decX", 0, 5), ("decX", 1, 5),
           ("incX", 7), ("incY", 19), ("halt",))+tuple(
    (op, *(q-SHIFT for q in nexts)) for op, *nexts in JOINT[len(FRONT):]
)


def clock(i):
    return 26*(i+1)


def scale(i):
    return 19*(i+1)


def closing(i):
    return 286*scale(i)+55


def deadline(i):
    return 286*scale(i)+26


def wire(y, i):
    return 13+105*clock(y)-clock(i)


def reference(t, j):
    return bit(12+39*t+j)


@lru_cache(maxsize=32)
def rail(y):
    if y < 0:
        raise ValueError("negative Y")
    blocks = (KEEP,)*26+((FLIP,)+(KEEP,)*25)*y
    return line(blocks, 0)


def encode(x, y, b, *, lo=None):
    """Exactly split input. The optional lo crops only below every sample cone."""
    if min(x, y) < 0 or b not in (0, 1):
        raise ValueError("expected two nonnegative amounts and one bit")
    a = scale(x)
    if lo is None or lo <= start(a):
        low = lower(a)
        lo = start(a)
    else:
        # The auxiliary Y=0 field of cropped has exactly 16 bits. Drop it.
        low = cropped(a, 0, lo).data[:-16]
    high = rail(y)
    medium = "".join(str(bit(12+j)) for j in range(6))
    return Row(low+medium+high.data[:-1]+str(int(b)), lo, high.left)


@dataclass(frozen=True)
class Event:
    tick: int
    state: State
    pins: str
    written: int | None
    value: int
    result: State


@dataclass(frozen=True)
class Trial:
    backend: str
    first: int | None
    through: int
    events: tuple
    edit: tuple | None


def read(c):
    q, x, y = c.read(8)
    return State(q-SHIFT, x, y)


def begin(x, y):
    if x < y:
        return Cursor(1, 1, 0, 8-572*(y-x), 8, 8), closing(x)+9
    return Cursor(0, 0, 0, 8-286*(x-y+1), 8, 8), closing(x)+5


def requests(x, y, legs):
    """Reserve a common cone for both input bits, including the live branch."""
    windows = []
    for i in range(min(x, y)+1):
        t = clock(i)
        j, p = 11+104*t, wire(y, i)
        windows.extend(((t, j-1, 3), (t+1, j, 1), (t, p-2, 3)))
        if i < y:
            k = 11-closing(i)+t+1
            windows.extend(((t+1, p-1, 1), (t+1, k, 3), (t+2, k+1, 1)))
    windows.append((closing(x), 6, 8))
    c, t = begin(x, y)
    while legs:
        windows.extend(((t, c.active-1, 3), (t+1, c.active+1-c.fast, 1)))
        sig = c.fast if c.active == 8 else 1-c.fast
        delay, c, idle = c.follow(8, sig, 1-sig)
        if idle is not None:
            windows.extend((t+k, idle+k, 1) for k in range(0, 8-idle+1, 143))
            legs -= 1
        t += delay
    alarms = [(i, -2, 4) for i in range(t+1)]
    return sorted(set(windows+alarms)), alarms, t


def replay(x, y, b, legs=0, backend="auto", *, flip=False, at=None):
    if min(x, y, legs) < 0 or b not in (0, 1):
        raise ValueError("expected nonnegative amounts, leg count and one bit")
    if flip and at is not None:
        raise ValueError("choose a single control edit")
    if flip:
        at = y
    if at is not None and not 0 <= at <= min(x, y):
        raise ValueError("the requested Y test is never reached")
    windows, alarms, through = requests(x, y, legs)
    row = encode(x, y, b, lo=min(j-t for t, j, _ in windows))
    edit = (clock(at), wire(y, at)) if at is not None else None
    name, raw = sample(row, windows, backend, flip=edit)
    z = dict(zip(windows, raw))
    first = next((q[0] for q in alarms if z[q] == "0011"), None)
    events, state = [], State(b, x, y)

    def record(tick, pins, written, value, nxt, *, changed=False):
        nonlocal state
        if not changed and nxt != state.step(MACHINE):
            raise AssertionError(("instruction", tick, state, pins, written, nxt))
        events.append(Event(tick, state, pins, written, value, nxt))
        state = nxt

    i = 0
    while True:
        t = clock(i)
        j, p = 11+104*t, wire(y, i)
        pins, w = z[t, j-1, 3], int(z[t+1, j, 1])
        incoming = z[t, p-2, 3]
        if pins != "1"+str(1-w)+"0" or state.pc != int(incoming[-1]):
            raise AssertionError(("Y", i, state, pins, w, incoming))
        changed = at == i
        current = int(incoming[-1]) ^ int(changed)
        if not w:
            if p != j+2:
                raise AssertionError(("terminal location", p, j))
            record(t, pins, w, current, State(4 if current else 6, state.x, 0), changed=changed)
            break
        v = int(z[t+1, p-1, 1])
        if incoming[:2] != "10" or v != 1-current:
            raise AssertionError(("toggle", i, incoming, v))
        record(t, pins, w, v, State(2+v, state.x, state.y-1), changed=changed)

        k = 11-closing(i)+t+1
        pins, written = z[t+1, k, 3], int(z[t+2, k+1, 1])
        zero = written != reference(t+2, k+1)
        if zero != (int(pins[0]) != reference(t+1, k)):
            raise AssertionError(("X", i, pins, written))
        nxt = State(5, 0, state.y) if zero else State(v, state.x-1, state.y)
        record(t+1, pins, written, v, nxt)
        if zero:
            break
        i += 1

    if state.pc == 6:
        if first != deadline(y):
            raise AssertionError(("alarm", first, deadline(y)))
        return Trial(name, first, through, tuple(events), edit)
    if first is not None or z[closing(x), 6, 8] != "00001101":
        raise AssertionError(("shield", first, closing(x)))
    c, t = begin(x, y)
    record(events[-1].tick+1, "", None, c.fast, read(c))
    while legs:
        j = c.active
        pins = z[t, j-1, 3]
        l, sig, r = map(int, pins)
        w = int(z[t+1, j+1-c.fast, 1])
        live = l == 1 and r == sig if c.fast else r == 1
        if not live or w == sig or (sig == c.fast) != (j == 8) or read(c) != state:
            raise AssertionError(("growth", t, state, pins, w))
        delay, nxt, idle = c.follow(8, sig, w)
        record(t, pins, w, w, read(nxt))
        if idle is not None:
            for k in range(0, 8-idle+1, 143):
                if (int(z[t+k, idle+k, 1]) == c.fast) != (idle+k == 8):
                    raise AssertionError(("return", t+k, idle+k))
            legs -= 1
        c, t = nxt, t+delay
    if t != through:
        raise AssertionError(("calendar", t, through))
    return Trial(name, first, through, tuple(events), edit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--bit", type=int, default=0, choices=(0, 1))
    parser.add_argument("--legs", type=int, default=0)
    edit = parser.add_mutually_exclusive_group()
    edit.add_argument("--flip", action="store_true", help="toggle the terminal")
    edit.add_argument("--at", type=int, help="toggle one selector at Y test i")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    record = replay(args.x, args.y, args.bit, args.legs, args.backend, flip=args.flip, at=args.at)
    for event in record.events:
        if event.state.pc < 7:
            print(event.tick, event.state, event.pins, "selector", event.value, "next", event.result)
    print("edit", record.edit, "first 0011", record.first, "checked through", record.through)
