"""Disjoint X and Y launches with a stationary 0011 detector.

Read both decrement branches from two fixed windows. On a surviving
orbit, feed the exact positive remainder into the joint growth loop.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_joint.compass_growth_counter_joint import Cursor, FRONT, MACHINE as JOINT
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT, PATTERN
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


ENTRY = len(FRONT)
SHIFT = ENTRY-4
MACHINE = (("decY", 1, 3), ("decX", 0, 2), ("incY", 16), ("halt",))+tuple(
    (op, *(q-SHIFT for q in labels)) for op, *labels in JOINT[ENTRY:]
)


def bit(i):
    return (PATTERN >> (i % 143)) & 1


def invert(u, pair):
    """Eight successive left inputs from the right pair, nearest first."""
    result = 0
    for k in range(8):
        out = ((u >> k) & 1) ^ int(bool(pair))
        result |= out << k
        pair = (out << 1) | (pair >> 1)
    return result


BACK = tuple(bytes(invert(u, p) for u in range(256)) for p in range(4))


def start(x):
    return 6-143*(64*x+13)


@lru_cache(maxsize=32)
def lower(x):
    """X alone. Pull one discrepancy back through a periodic wall."""
    if x < 0:
        raise ValueError("negative X")
    ticks = 286*x+55
    front = 11-ticks
    width = front-start(x)+1
    size = (width+7)//8
    target = bytes(sum(bit(23-8*i-j) << j for j in range(8)) for i in range(size))
    data = bytearray(target)
    data[0] ^= 1
    for d in range(1, ticks+1):
        pair = 2*bit(24-40*d)+bit(25-40*d)
        for i, u in enumerate(data):
            v = BACK[pair][u]
            data[i] = v
            pair = v >> 6
    patch = f"{int.from_bytes(data, 'little'):0{size*8}b}"[-width:]
    return patch+"".join(str(bit(12+j)) for j in range(front+1, 0))


def upper(y):
    """Y alone. Periodic material, three ones, then blank."""
    if y < 0:
        raise ValueError("negative Y")
    return "".join(str(bit(12+j)) for j in range(13+143*y))+"111"


def encode(x, y):
    return Row(lower(x)+upper(y), start(x), LEFT)


@dataclass(frozen=True)
class Event:
    tick: int
    state: State
    pins: str
    written: int | None
    result: State


@dataclass(frozen=True)
class Trial:
    backend: str
    events: tuple
    first: int | None
    through: int


def read(c):
    q, x, y = c.read(8)
    return State(q-SHIFT, x, y)


def growth_windows(tick, amount, legs):
    """Reserve cone samples, including the return of each unused probe."""
    c = Cursor(1, 1, 0, 8-572*amount, 8, 8)
    probes = []
    while legs:
        probes.extend(((tick, c.active-1, 3), (tick+1, c.active+1-c.fast, 1)))
        raw = c.fast if c.active == 8 else 1-c.fast
        delay, c, idle = c.follow(8, raw, 1-raw)
        if idle is not None:
            probes.extend((tick+k, idle+k, 1) for k in range(0, 8-idle+1, 143))
            legs -= 1
        tick += delay
    return probes, tick


def replay(x, y, legs=1, backend="auto"):
    """Replay the fixed source and check every detector tick on the same row."""
    if min(x, y, legs) < 0:
        raise ValueError("expected nonnegative inputs")
    row = encode(x, y)
    windows = []
    for i in range(min(x, y)+1):
        t = 286*i
        windows.extend(((t+25, 0, 3), (t+26, 1, 1)))
        if i < y:
            windows.extend(((t+52, 2, 3), (t+53, 3, 1)))
    through = 286*y+26
    if x < y:
        windows.append((286*x+55, 6, 8))
        extra, through = growth_windows(286*x+64, y-x, legs)
        windows.extend(extra)

    receiver = [(t, -2, 4) for t in range(through+1)]
    windows = sorted(set(windows+receiver))
    name, raw = sample(row, windows, backend)
    z = dict(zip(windows, raw))
    first = next((q[0] for q in receiver if z[q] == "0011"), None)
    state = State(0, x, y)
    events = []

    def record(tick, pins, written, result):
        nonlocal state
        if result != state.step(MACHINE):
            raise AssertionError(("instruction", tick, state, pins, written, result))
        events.append(Event(tick, state, pins, written, result))
        state = result

    t = 0
    while True:
        pins, w = z[t+25, 0, 3], int(z[t+26, 1, 1])
        if pins != "10"+str(1-w):
            raise AssertionError(("Y", t, pins, w))
        record(t+25, pins, w, State(3, state.x, 0) if w else State(1, state.x, state.y-1))
        if w:
            if first != t+26 or first != through:
                raise AssertionError(("halt", first, t))
            return Trial(name, tuple(events), first, through)
        pins, w = z[t+52, 2, 3], int(z[t+53, 3, 1])
        if pins != "00"+str(w):
            raise AssertionError(("X", t, pins, w))
        record(t+52, pins, w, State(0, state.x-1, state.y) if w else State(2, 0, state.y))
        if not w:
            break
        t += 286

    if first is not None or z[t+55, 6, 8] != "00001101":
        raise AssertionError(("shield", t, first))
    c = Cursor(1, 1, 0, 8-572*(state.y+1), 8, 8)
    record(t+55, "", None, read(c))
    t += 64
    while legs:
        j = c.active
        pins = z[t, j-1, 3]
        a, signal, b = map(int, pins)
        w = int(z[t+1, j+1-c.fast, 1])
        live = a == 1 and b == signal if c.fast else b == 1
        if not live or w == signal or (signal == c.fast) != (j == 8) or read(c) != state:
            raise AssertionError(("growth", state, t, pins, w))
        delay, nxt, idle = c.follow(8, signal, w)
        record(t, pins, w, read(nxt))
        if idle is not None:
            for k in range(0, 8-idle+1, 143):
                if (int(z[t+k, idle+k, 1]) == c.fast) != (idle+k == 8):
                    raise AssertionError(("reset", t+k, idle+k))
            legs -= 1
        c, t = nxt, t+delay
    if t != through:
        raise AssertionError(("calendar", t, through))
    return Trial(name, tuple(events), first, through)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--legs", default=1, type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    result = replay(args.x, args.y, args.legs, args.backend)
    print("first 0011", result.first, "checked through", result.through)
    for event in result.events:
        if event.state.pc < 4 or event.state.pc != event.result.pc and event.result.pc in (4, 16):
            print(event.tick, event.state, event.pins, event.written, "next", event.result)
