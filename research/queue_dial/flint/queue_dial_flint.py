"""One downstream moving cell receives every enabled Flint decision."""
from itertools import product

from research.general.orbits.orbits import sample
from research.queue_dial.dawn.queue_dial_dawn import sky
from research.general.rule30.rule30 import Row

PINS = (0, 2, 17, 21, 23)
HIGH = frozenset((1, 30, 7, 24, 5, 26, 6, 25, 9, 22))
STAMP = "0?1?0?????????1?1??????01"


def matches(bits):
    return all(a == "?" or a == b for a, b in zip(STAMP, bits, strict=True))


def port(bits):
    return int("".join(bits[j] for j in PINS), 2) in HIGH


def print_times(bits):
    return [t for t in range(len(bits)-24) if matches(bits[t:t+25])]


def trace(angle, high, initial, duration=228, backend="auto", edit=None):
    """An ordinary local orbit. Optional edit is on the sender, one cell east."""
    right = "".join(str(sky(angle+1+i)) for i in range(12))
    x = Row(f"{initial}{sky(angle)^high}", -1, "0", right)
    change = None if edit is None else (edit, edit)
    mode, cells = sample(x, [(u, u-1, 1) for u in range(duration)], backend, flip=change)
    return mode, "".join(cells)


def check(angle, high, initial, backend="auto", edits=(0, 29, 68, 135)):
    mode, v = trace(angle, high, initial, backend=backend)
    if port(v) != bool(high):
        raise AssertionError("five-sample decoder failed")
    hits = print_times(v)
    for c in range(136):
        if any(c <= t < c+68 for t in hits) != bool(high):
            raise AssertionError("bad sliding strip")
    for c in edits:
        _, changed = trace(angle, high, initial, c+92, mode, edit=c)
        if changed[:c+1] != v[:c+1] or bool(print_times(changed[c:])) == bool(high):
            raise AssertionError("sender intervention failed to reverse verdict")
    return mode, hits


def startup(backend="auto"):
    x = Row("0"*56, 0, "111111000000")
    mode, cells = sample(x, [(t, t-13, 1) for t in range(10, 35)], backend)
    v = "".join(cells)
    if not matches(v):
        raise AssertionError("missing early collision")
    return mode, v


if __name__ == "__main__":
    print("startup", *startup())
    for angle, high, initial in product(range(12), range(2), range(2)):
        mode, hits = check(angle, high, initial)
        print(mode, angle, high, initial, hits)
