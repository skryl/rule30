#!/usr/bin/env python3
"""Sample one exact opening of the zero-controlled signed byte update."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.overview.compass import stock
from research.double_tape.overview.double_tape import _natural
from research.double_tape.gapped.double_tape_gapped import code
from research.general.packets.relay import evolve

FACTOR = 2**66
PERIOD = 2020*FACTOR
LEFT_UNIT = 202*FACTOR
RIGHT_UNIT = 1818*FACTOR
LOW = 94
RAYS = (186, 183, 180, 168, 148, 128, 116, 94)
CLOSE = (11, 11, 11, 19, 30, 42, 49, 62)
SOURCE = {200: 1, **dict(zip(RAYS[2:], CLOSE[2:]))}


def program(b, up):
    """Return the 106 cells at relative coordinates 94 through 199."""
    _natural(b, up)
    if b >= 256 or up > 1:
        raise ValueError("expected a byte and a direction bit")
    w = code(b & 7, up)
    for i, (width, down, inc) in enumerate(((12, 1894, 1910),
                                            (20, 339970, 238720),
                                            (20, 3028, 289806),
                                            (12, 1478, 428),
                                            (22, 201898, 881472)), start=3):
        w = (w << width) | (inc if up else down) | ((b >> i) & 1)
    return w


@dataclass(frozen=True)
class Sparse:
    """Compute any cell of Byte.machine without allocating the stock intervals."""

    left: int
    origin: int
    endpoint: int
    body: int

    def __getitem__(self, j):
        i = j-self.origin
        if i < LOW:
            return 0 if j == self.left else stock(j)
        if i < 200:
            return (self.body >> (i-LOW)) & 1
        if i == 200:
            return 1
        return 0 if j == self.endpoint else stock(i+11*1928)

    def window(self, start, width):
        return sum(self[start+i] << i for i in range(width))


def machine(l, n, b, up, *, spacing=None):
    w = l if spacing is None else spacing
    _natural(l, n, w)
    if l > w:
        raise ValueError("spacing must be at least the left input")
    o = 202*(FACTOR*w+1)
    return Sparse(200+LEFT_UNIT*l, o, o+202+RIGHT_UNIT*n, program(b, up))


@dataclass(frozen=True)
class Observation:
    old: int
    flag: int
    new: int
    writes: tuple[int, ...]


def sample(x, *, force=None):
    """Read the raw byte from an exact 125-cell opening cone, low ray first.

    Optional force=(ray, bit) assigns just that cell after its natural
    value has been observed. Only later readings reflect the edit.
    """
    if force is not None and (len(force) != 2 or force[0] not in SOURCE or force[1] not in (0, 1)):
        raise ValueError("supply a flag or carry ray and one bit")
    old = sum(((x >> (r-LOW)) & 1) << i for i, r in enumerate(RAYS))
    clock = 0
    result = []
    for t, r in zip((1, *CLOSE), (200, *RAYS)):
        x = evolve(x, t-clock)
        clock = t
        bit = (x >> (r-LOW)) & 1
        result.append(bit)
        if force is not None and force[0] == r and force[1] != bit:
            x ^= 1 << (r-LOW)
    return Observation(old, result[0], sum(bit << i for i, bit in enumerate(result[1:])),
                       tuple(result[1:]))


def replay(l, n, b, up, *, spacing=None, force=None):
    """Run the opening 62 ticks. Full countdown periods are symbolic."""
    row = machine(l, n, b, up, spacing=spacing)
    return sample(row.window(row.origin+LOW, 125), force=force)


def margins(b, up, hit):
    """Return the guaranteed number of determined cells from each output onward."""
    _natural(hit)
    if hit > 1:
        raise ValueError("expected one flag bit")
    x = program(b, up) | ((9+4*(1-hit)) << 106)
    width = 110
    clock = 0
    result = []
    for t, r in zip(CLOSE, RAYS):
        for _ in range(t-clock):
            width -= 2-((x >> (width-1)) & 1)
            x = evolve(x, 1)
        result.append(width-(r-LOW))
        clock = t
    return tuple(result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("l", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("b", type=int, choices=range(256), metavar="BYTE")
    parser.add_argument("--up", action="store_true")
    parser.add_argument("--force", nargs=2, type=int, metavar=("RAY", "BIT"))
    args = parser.parse_args()
    print(replay(args.l, args.n, args.b, int(args.up), force=args.force))
