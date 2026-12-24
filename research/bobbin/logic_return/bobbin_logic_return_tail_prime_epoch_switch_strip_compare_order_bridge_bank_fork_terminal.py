"""Replay autonomous literal-input gates selecting the next physical tap."""

from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


FIRST = 482609
SECOND = 603583
SHORT, MIDDLE, LONG = 527724, 634886, 645655
PINS = (482607, 482606, 603581, 603578)
ROOT = (0xffff, 0xaaaa, 0xcccc, 0xd2d2, 0x27d8, 0x73df, 0x5393,
        0x1c43, 0xdc37, 0xe260, 0x294b, 0x2568, 0x7476)
MASK = 0xffff


def column(a, b):
    """Resolve one cyclic 16-bit column by ordinary scalar recurrence."""
    if not b:
        raise ValueError("a passive column needs its own outlet")
    z = 0
    for _ in range(16):
        state = a ^ (b | z)
        z = ((state << 1) & MASK) | (state >> 15)
    if (a ^ (b | z)) != ((z >> 1) | ((z & 1) << 15)):
        raise AssertionError("column equation")
    return z


def outlet(x):
    if x.bit_count() & 1:
        raise ValueError("the next tap doubles the period")
    z = 0
    for t in range(15):
        z |= (((x ^ z) >> t) & 1) << (t+1)
    return z, z ^ MASK


@lru_cache(maxsize=1)
def preparation():
    """A common blank-ended prefix. Keep temporal phase one."""
    bits = bytearray()
    a, b = 0, 0
    for start in ROOT:
        if start not in outlet(a):
            raise AssertionError("outlet")
        a, b = 0, start
        while b:
            bits.append(48+((b >> 1) & 1))
            a, b = b, column(a, b)
        bits.append(48)
    if len(bits) != SECOND or outlet(a) != (0x39a8, 0xc657):
        raise AssertionError("second guard")
    bits.append(48)
    if any(bits[i] != 48 for i in PINS):
        raise AssertionError("literal inputs")
    return bits.decode()


def place(patch, pins, data):
    if len(data) != len(pins) or any(b not in (0, 1) for b in data):
        raise ValueError("one bit per pin")
    row = bytearray(patch, "ascii")
    for i, b in zip(pins, data):
        row[i] ^= b
    return Row(row.decode())


def encode(a, b, c, d):
    return place(preparation(), PINS, (a, b, c, d))


def target(a, b, c, d):
    return SHORT if a | b else LONG if c & d else MIDDLE


def local(row, pins, backend="auto"):
    a, b, c, d = pins
    windows = [(3, FIRST-3, 1), (8, SECOND-8, 1)]
    _, data = sample(row, windows, backend)
    expected = [str(1-(a | b)), str(c & d)]
    if data != expected:
        raise AssertionError(("gates", pins, data, expected))
    return tuple(map(int, data))


def tap(row, j, tick, backend="auto"):
    """Confirm the first difference and the full 32-tick return."""
    windows = [(u, -u, j+1) for u in (tick, tick+16, tick+32)]
    name, (x, y, z) = sample(row, windows, backend)
    if x[:-1] != y[:-1] or x[-1] == y[-1] or x != z:
        raise AssertionError(("tap", j, tick))
    return name


def replay(pins, backend="auto"):
    row = encode(*pins)
    bits = local(row, pins, backend)
    j = target(*pins)
    # Reproduce the proved calendar in an earlier matching phase.
    tick = 90880
    probes = [(1, SHORT, (1-bits[0], 0)), (3, SHORT, (bits[0], bits[0]))]
    if bits[0]:
        probes.append((4, MIDDLE, (1, bits[1])))
        if bits[1]:
            probes.append((5, LONG, (1, 0)))
    windows = [(tick, -tick, j+1)]
    for offset, k, _ in probes:
        u = tick+offset
        windows.extend(((u, k-2-u, 3), (u+1, k-u-1, 1)))
    windows.extend((u, -u, j+1) for u in (tick+16, tick+32))
    name, (x, *data, y, z) = sample(row, windows, backend)
    if x[:-1] != y[:-1] or x[-1] == y[-1] or x != z:
        raise AssertionError(("active address", pins, j, tick))
    for (offset, k, pair), current, following in zip(probes, data[::2], data[1::2]):
        left, guard, old = map(int, current)
        if (left, guard) != pair or int(following) != (left ^ (guard | old)):
            raise AssertionError(("write", pins, offset, k))
    return bits, j, name


if __name__ == "__main__":
    for word in product(range(2), repeat=4):
        print(word, replay(word), flush=True)
