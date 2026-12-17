"""Emit two direct Rule 110 updates and perturb any of three earlier outputs."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.duplex.forward_loom_braid_duplex import update
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

COMMAND = 7673154
SEED = 16529
CODES = (16529, 6153, 10129, 25801, 145, 12297, 10129, 28361,
         16529, 6153, 10129, 9417, 145, 12297, 6033, 11977,
         16529, 6153, 10129, 25801, 145, 12297, 10129, 28361,
         16529, 6153, 10129, 9417, 16529, 12297, 6033, 11977)


def board(bits, *, target="", east="", right="0", backend="auto"):
    """Encode the raw stream one bit at a time. No reference updates are used."""
    n = len(binary(bits))
    if not n:
        raise ValueError("at least one bit required")
    y = 0
    for s in bits[1:]+"0":
        y = _evolve((y << 23) | (COMMAND ^ int(s)), 13)
    tape = preload(binary(target)+word(y, 23*n), 13*n, (0,), backend)
    return Row(tape+word(SEED ^ int(bits[0]), 15)+binary(east), -len(tape), right=right)


def first(i):
    return 13*i+35, -10*i-19


def second(i):
    return 13*i+65, -10*i-35


@dataclass(frozen=True)
class Trace:
    backend: str
    first: str
    second: str


def replay(bits, *, target="", east="", right="0", backend="auto"):
    """Check sampled commands, physical codewords and both lines of raw results."""
    row = board(bits, target=target, east=east, right=right, backend=backend)
    n = len(bits)
    windows = [(13*i, -10*i-23, 38) for i in range(n)]
    windows.append((13*n, -10*n-len(target), len(target)+15))
    windows.extend((*first(i), 1) for i in range(n-2))
    windows.extend((*second(i), 1) for i in range(n-4))
    windows.sort()
    name, cells = sample(row, windows, backend=backend)
    raw = dict(zip(windows, cells))
    padded = "00000"+bits+"0"
    for i in range(n+1):
        data = CODES[int(padded[i:i+5], 2)] ^ int(padded[i+5])
        if i < n:
            command = word(COMMAND ^ int(padded[i+6]), 23)
            observed = raw[13*i, -10*i-23, 38]
        else:
            command = target
            observed = raw[13*n, -10*n-len(target), len(target)+15]
        if observed != command+word(data, 15):
            raise AssertionError(("station", i))
    a = "".join(raw[first(i)+(1,)] for i in range(n-2))
    b = "".join(raw[second(i)+(1,)] for i in range(n-4))
    expected = update(bits)
    if a != expected or b != update(expected):
        raise AssertionError(("output", a, b))
    return Trace(name, a, b)


@dataclass(frozen=True)
class Contact:
    before: str
    assigned: str
    result: int
    restored: bool


def contact(bits, assigned, i=0, *, east="", right="0", backend="auto"):
    """Assign the three first-layer samples on a 00010 window in a diagnostic run."""
    if i not in range(len(bits)-4) or bits[i:i+5] != "00010":
        raise ValueError("select a window containing 00010")
    if len(binary(assigned)) != 3:
        raise ValueError("three assigned bits required")
    row = board(bits, east=east, right=right, backend=backend)
    sites = [first(i+j) for j in range(3)]
    flips = [loc for loc, x, y in zip(sites, "011", assigned) if x != y]
    windows = [(*loc, 1) for loc in sites]
    tick, site = second(i)
    windows.extend(((tick, site-15, 15), (tick, site, 1)))
    windows.extend((*first(j), 1) for j in range(i+3, len(bits)-2))
    windows.extend((*second(j), 1) for j in range(i+1, len(bits)-4))
    windows.sort()
    _, cells = sample(row, windows, backend=backend, flips=flips)
    raw = dict(zip(windows, cells))
    prior = "".join(raw[loc+(1,)] for loc in sites)
    result = int(raw[tick, site, 1])
    state = raw[tick, site-15, 15]
    u, v, w = map(int, assigned)
    expected = int(u or not v) ^ w
    if prior != "011" or result != expected:
        raise AssertionError(("contact", prior, result, expected))
    pin = int((bits+"0")[i+5])
    restored = state == word(10129 ^ pin, 15)
    if restored != bool(w):
        raise AssertionError(("restore", state, w))
    if restored:
        a = update(bits)
        b = update(a)
        if any(raw[first(j)+(1,)] != a[j] for j in range(i+3, len(a))):
            raise AssertionError("subsequent first result")
        if any(raw[second(j)+(1,)] != b[j] for j in range(i+1, len(b))):
            raise AssertionError("subsequent second result")
    return Contact(prior, assigned, result, restored)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00010110101001101")
    parser.add_argument("--assign", help="replace first samples at a 00010 window")
    parser.add_argument("--index", type=int, default=0)
    args = parser.parse_args()
    print(replay(args.bits))
    if args.assign is not None:
        print(contact(args.bits, args.assign, args.index))


if __name__ == "__main__":
    main()
