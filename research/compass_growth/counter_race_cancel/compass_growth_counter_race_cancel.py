"""Two physical counter arrivals cancel exactly on equality.

The stationary four-site receiver sees X alone or Y alone. The two
arrivals together leave a stable, repeatedly readable marker. The
optional wake is one change in the initial negative half of the row.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_joint.compass_growth_counter_joint import FRONT, MACHINE as JOINT, Cursor
from research.compass_growth.counter_race.compass_growth_counter_race import BACK, Event, bit, upper
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


GROW = 5
SHIFT = len(FRONT)-GROW
MACHINE = (("decY", 1, 2), ("decX", 0, 4), ("decX", 4, 3), ("incX", GROW),
           ("halt",))+tuple(
    (op, *(q-SHIFT for q in labels)) for op, *labels in JOINT[len(FRONT):]
)


def meet(i):
    return 286*(i+1)+3


def start(x):
    return 6-143*(64*(x+1)+1)


def wake_tick(x, d):
    return meet(x)+38+11*d


@lru_cache(maxsize=32)
def lower(x):
    """Pull back the single prescribed difference at site 6 of phase three."""
    ticks = meet(x)
    front = 6-ticks
    width = front-start(x)+1
    n = (width+7)//8
    row = bytearray(sum(bit(135-8*i-j) << j for j in range(8)) for i in range(n))
    row[0] ^= 1
    for d in range(1, ticks+1):
        p = 2*bit(136-40*d)+bit(137-40*d)
        for i, u in enumerate(row):
            v = BACK[p][u]
            row[i] = v
            p = v >> 6
    prefix = f"{int.from_bytes(row, 'little'):0{8*n}b}"[-width:]
    return prefix+"".join(str(bit(12+j)) for j in range(front+1, 0))


def encode(x, y, wake=None):
    if min(x, y) < 0 or wake is not None and wake < 0:
        raise ValueError("expected nonnegative amounts and wake index")
    lo = start(x)
    patch = lower(x)
    if wake is not None:
        j = -2-wake_tick(x, wake)
        if j < lo:
            n = (lo-j+142)//143
            patch = LEFT[::-1]*n+patch
            lo -= 143*n
        k = j-lo
        patch = patch[:k]+str(1-int(patch[k]))+patch[k+1:]
    return Row(patch+upper(y+1), lo, LEFT)


def read(c):
    q, x, y = c.read(8)
    return State(q-SHIFT, x, y)


def start_growth():
    return Cursor(0, 0, 0, 8-286, 8, 8)


def growth(t, legs):
    c = start_growth()
    windows = []
    while legs:
        windows.extend(((t, c.active-1, 3), (t+1, c.active+1-c.fast, 1)))
        sig = c.fast if c.active == 8 else 1-c.fast
        delay, c, idle = c.follow(8, sig, 1-sig)
        if idle is not None:
            windows.extend((t+k, idle+k, 1) for k in range(0, 8-idle+1, 143))
            legs -= 1
        t += delay
    return windows, t


@dataclass(frozen=True)
class Trial:
    backend: str
    events: tuple
    first: int | None
    through: int
    markers: int
    edit: tuple | None


def replay(x, y, legs=0, backend="auto", *, release=None, remove_x=False,
           add_y=False, wake=None):
    row = encode(x, y, wake)
    if legs < 0 or release is not None and release < 0:
        raise ValueError("negative legs or release index")
    if sum((release is not None, remove_x, add_y, wake is not None)) > 1:
        raise ValueError("choose one diagnostic")
    t0 = meet(min(x, y))
    through = t0+34
    windows = []
    for i in range(min(x, y)+1):
        u = meet(i)
        windows.extend(((u-1, 12, 3), (u, 6, 8), (u+1, 7, 1)))
    edit = None
    if release is not None:
        if x != y:
            raise ValueError("the repeatable marker requires equality")
        edit = t0+7+11*release, 8
        through = max(through, edit[0]+16)
    elif remove_x:
        if x > y:
            raise ValueError("X is still positive when Y reports")
        edit = t0, 6
        through = max(through, meet(y)+23)
    elif add_y:
        if x >= y:
            raise ValueError("Y is already zero")
        edit = t0, 13
    elif wake is not None:
        through = max(through, wake_tick(x, wake))
    elif x == y:
        extra, end = growth(t0+2, legs)
        windows.extend(extra)
        through = max(through, end)
    markers = []
    if (x == y and not remove_x) or add_y:
        end = edit[0] if release is not None else through
        if wake is not None:
            end = t0+7+11*wake
        markers = [(t, 8, 3) for t in range(t0+7, end+1, 11)]
    alarms = [(t, -2, 4) for t in range(through+1)]
    windows = sorted(set(windows+alarms+markers))
    name, raw = sample(row, windows, backend, flip=edit)
    z = dict(zip(windows, raw))
    first = next((q[0] for q in alarms if z[q] == "0011"), None)
    if any(z[q] != "000" for q in markers):
        raise AssertionError("missing collision marker")

    # Diagnostics use their own physical verdict, separate from the ordinary table.
    if edit is not None or wake is not None:
        if release is not None:
            expected = edit[0]+16
        elif remove_x:
            expected = meet(y)+23
        elif add_y:
            expected = None
        elif x == y:
            expected = wake_tick(x, wake)
        else:
            expected = t0+(23 if y < x else 34)
        if first != expected:
            raise AssertionError(("diagnostic", first, expected))
        return Trial(name, (), first, through, len(markers), edit)

    events, state = [], State(0, x, y)

    def record(tick, pins, written, nxt):
        nonlocal state
        if nxt != state.step(MACHINE):
            raise AssertionError(("instruction", tick, state, pins, written, nxt))
        events.append(Event(tick, state, pins, written, nxt))
        state = nxt

    i = 0
    while True:
        t = meet(i)
        pins, port = z[t-1, 12, 3], z[t, 6, 8]
        right, left = int(port[-1]), int(z[t+1, 7, 1])
        if pins != "00"+str(right) or port != str(left)+"000100"+str(right):
            raise AssertionError(("raw contact", t, pins, port, left, right))
        record(t-1, pins, right, State(1+right, state.x, max(0, state.y-1)))
        pc = 4 if left != right else 3 if left else 0
        record(t, port[:3], left, State(pc, max(0, state.x-1), state.y))
        if left or right:
            break
        i += 1
    if state.pc == 4:
        if first != t+(23 if right else 34):
            raise AssertionError(("report", t, first))
        return Trial(name, tuple(events), first, through, 0, None)
    if first is not None:
        raise AssertionError(("false report", first))
    c = start_growth()
    record(t+1, "", None, read(c))
    t += 2
    while legs:
        j = c.active
        pins = z[t, j-1, 3]
        a, sig, b = map(int, pins)
        w = int(z[t+1, j+1-c.fast, 1])
        live = a == 1 and b == sig if c.fast else b == 1
        if not live or w == sig or (sig == c.fast) != (j == 8) or read(c) != state:
            raise AssertionError(("growth", t, state, pins, w))
        delay, nxt, idle = c.follow(8, sig, w)
        record(t, pins, w, read(nxt))
        if idle is not None:
            for k in range(0, 8-idle+1, 143):
                if (int(z[t+k, idle+k, 1]) == c.fast) != (idle+k == 8):
                    raise AssertionError(("return", t+k, idle+k))
            legs -= 1
        c, t = nxt, t+delay
    return Trial(name, tuple(events), first, through, len(markers), None)


def receiver(x, y, i, backend="auto"):
    """Sample an actual positive contact. Test just two bits of its 72-cell cone."""
    if not 0 <= i < min(x, y):
        raise ValueError("expected two positive remainders at this contact")
    name, (actual,) = sample(encode(x, y), [(meet(i), -36, 72)], backend)
    answers = {}
    for p in "01":
        for q in "01":
            data = list(actual)
            data[42], data[49] = p, q
            _, frames = sample(Row("".join(data), -36), [(t, -2, 4) for t in range(35)], name)
            answers[p+q] = next((t for t, word in enumerate(frames) if word == "0011"), None)
    return answers


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--legs", default=0, type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--release", type=int, help="flip the marker on visit m")
    mode.add_argument("--remove-x", action="store_true", help="remove the X contact")
    mode.add_argument("--add-y", action="store_true", help="add the Y contact at X zero")
    mode.add_argument("--wake", type=int, help="prepare the later launch on the initial row")
    mode.add_argument("--receiver", type=int, help="try both pins on positive comparison i")
    args = parser.parse_args()
    if args.receiver is not None:
        print("first hit within 34 ticks", receiver(args.x, args.y, args.receiver, args.backend))
    else:
        trial = replay(args.x, args.y, args.legs, args.backend, release=args.release,
                       remove_x=args.remove_x, add_y=args.add_y, wake=args.wake)
        for e in trial.events:
            if e.state.pc < GROW:
                print(e.tick, e.state, e.pins, e.written, "next", e.result)
        print("markers", trial.markers, "edit", trial.edit, "first 0011", trial.first,
              "checked through", trial.through)
