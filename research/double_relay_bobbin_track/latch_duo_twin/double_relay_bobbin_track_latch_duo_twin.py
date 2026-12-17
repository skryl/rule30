"""Two AND contacts on one ordinary Rule 30 orbit and one Flare gate.

The source fixture has four physical data bits at the same site on ticks
0, 1, 2, and 4. A separate symbolic replay checks the command separation
on the padded latch, whose actual physical dates are too large to run.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.latch_duo_shutter.double_relay_bobbin_track_latch_duo_shutter import accepted
from research.flare.first.flare_first import bit, packed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def header(a, b, c, d):
    if any(k not in (0, 1) for k in (a, b, c, d)):
        raise ValueError("need four binary values")
    return 0x840 | ((1-a) << 8) | (b << 9) | (c << 12) | (d << 13)


def anchor(t):
    """Smallest of a convenient family with phase 122 on the gate."""
    return 104*t+227


def direct(a, b, c, d, *, tail="0"):
    """Untimed 14-bit literal input with a 29-blank guard."""
    left = "".join(str(bit(121-k)) for k in range(143))
    return Row(packed(header(a, b, c, d), 43), anchor(0), left, tail)


def prepare(z, t=4):
    """Repair only the west from observations strictly before admission.

    Bit zero of z starts the rightward characteristic ending at A+13.
    The data inputs a,b,c are literal reads from that site's past. The
    current d and both ANDs are absent from the repair calculation.
    """
    if z < 0 or t < 3:
        raise ValueError("need a nonnegative source and three earlier dates")
    x, y, w = z, 0, 0
    data = []
    for j in range(t):
        if j < 3:
            data.append((x >> (t-j)) & 1)
        y |= (x & 1) << j
        w |= ((x >> 1) & 1) << j
        x ^= (x >> 1) | (x >> 2)
    target = header(*data, 0)
    width = 31*t+13
    west = bytearray(width)
    for j in reversed(range(width)):
        off = j-width+13
        wanted = bit(122+off) if off < 0 else (target >> off) & 1
        v = 0
        for k in reversed(range(t)):
            wanted ^= ((y | w) >> k) & 1
            v |= wanted << k
        west[j] = 48+(v & 1)
        y, w = v, y
    start = anchor(t)+13-t-width
    left = "".join(str(bit(38+start-j-1)) for j in range(143))
    return Row(west.decode("ascii")+f"{z:b}"[::-1], start, left)


def fixtures():
    """Construct all sixteen short beams by inverting four finite cones."""
    result = {}
    for raw in range(1 << 9):
        z = raw & 1
        for j in range(4):
            n = 30+2*j
            x = ((raw >> (1+2*j)) & 3) << n
            for i in reversed(range(n)):
                x |= (((z >> i) ^ (x >> (i+1) | x >> (i+2))) & 1) << i
            z = x
        _, data = sample(prepare(z), [(s, anchor(4)+13, 1) for s in (0, 1, 2, 4)], "python")
        k = "".join(data)
        result[k] = min(result.get(k, z), z)
    return result


@dataclass(frozen=True)
class Report:
    data: str
    pins: str
    nand: int
    contacts: str
    missed: int | None
    double_zero: int | None
    horizon: int


def replay(row, t=0, *, inhibit=False, backend="auto"):
    """Read raw columns. A selected NAND edit follows its own sample."""
    x = anchor(t)
    _, pins = sample(row, [(t, x, 43), (t+2, x+8, 1)], backend)
    w, n = pins
    if t:
        _, readings = sample(row, [(s, x+13, 1) for s in (0, 1, 2, t)], backend)
        data = "".join(readings)
    else:
        data = str(1-int(w[8]))+w[9]+w[12:14]
    if w != packed(header(*map(int, data)), 43):
        raise ValueError("need the registered pins and 29 blanks on admission")
    change = (t+2, x+8) if inhibit and n == "0" else None
    _, contacts = sample(row, [(t+16, x, 1), (t+38, x, 1)], backend, flip=change)
    end = t+2*x+68
    _, column = sample(row, [(s, 2, 1) for s in range(end+1)], backend, flip=change)
    missed = next((i for i in range(11, end+1) if column[i] != column[i-11]), None)
    pair = next((i for i in range(1, end+1) if column[i-1] == column[i] == "0"), None)
    return Report(data, w[:14], int(n), "".join(contacts), missed, pair, end)


def twin_starts(payload, word, commands=1600):
    starts = accepted(payload, word, commands)
    return [i for i in starts if i+88 in starts]


if __name__ == "__main__":
    for data, z in sorted(fixtures().items()):
        row = prepare(z)
        normal = replay(row, 4)
        blocked = replay(row, 4, inhibit=True)
        print(data, hex(z), normal.nand, normal.contacts, normal.missed, blocked.missed)
    print("Duo", twin_starts("001", "0"*11))
