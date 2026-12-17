"""Replay linked operand choices on a single finite prefix of Rule 30 rays.

Use four literal bits per record, optionally followed by /gap. Inverses
recover checkpoint rows at the dates in Rule30/ForwardChainClock.lean.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.ring_scan.ring_scan import bits, pack, passes, push, text

HEAD = "a00000b10010000001000000100000c11d0000100000010100000000110"
LINE = "010001001100"
END = "00111000000101100"
MARKERS = ("100110", "010011")
INPUTS = (0, 6, 30, 33)


@dataclass(frozen=True)
class Command:
    cells: tuple
    gap: int = 0

    def __post_init__(self):
        if len(self.cells) != 4 or set(self.cells) - {0, 1}:
            raise ValueError("A record needs four bits.")
        if not isinstance(self.gap, int) or self.gap < 0:
            raise ValueError("The gap must be a nonnegative integer.")

    @property
    def width(self):
        return 89 + 3 * self.gap

    def gates(self):
        a, b, c, d = self.cells
        return 1 - a * b, c | d

    def apply(self, selector):
        return self.gates()[1 - selector]

    def packet(self):
        head = HEAD.translate(str.maketrans("abcd", text(self.cells)))
        return tuple(map(int, head + LINE + "0" * (1 + 3 * self.gap) + END))


INVERT = Command((1, 1, 1, 0))


def parse(word):
    cells, sep, gap = word.partition("/")
    return Command(tuple(map(int, cells)), int(gap) if sep else 0)


def base(script, n):
    return 6 + sum(c.width for c in script[:n]) + max(0, n - len(script)) * INVERT.width


def stamp(script, n, r):
    return (1 << (base(script, n + 2) + n * n + r)) - r


def seed(selector, script, width):
    """Exact initial prefix. No knowledge of the future selectors is used."""
    if selector not in (0, 1) or width < 0:
        raise ValueError("Use a one-bit selector and nonnegative width.")
    commands, length = [], 6
    while length < width:
        c = script[len(commands)] if len(commands) < len(script) else INVERT
        commands.append(c)
        length += c.width
    tail, size = 0, 0
    for c in reversed(commands):
        tail = pack(c.packet()) | ((push(tail) & ((1 << size) - 1)) << c.width)
        size += c.width
    return bits(pack(MARKERS[selector]) | (tail << 6), width)


@dataclass(frozen=True)
class Read:
    base: int
    cells: tuple
    nand: int
    disjunction: int
    selector: int
    written: int
    delivered: int


def sweep(selector, script, n):
    """Display records 0 through n, each at its designated read phase."""
    x = seed(selector, script, base(script, n + 2))
    y = passes(x, 1)
    z = passes(y, 3)
    w = passes(z, 1)
    i = 6
    for k in range(n + 1):
        c = script[k] if k < len(script) else INVERT
        cells = tuple(x[i + j] for j in INPUTS)
        r = Read(i, cells, y[i + 8], y[i + 34], z[i + 4], z[i + 71], w[i + c.width + 4])
        assert x[i:i + c.width] == c.packet()
        assert r.selector == selector and (r.nand, r.disjunction) == c.gates()
        assert z[i + 57] == r.written == c.apply(selector) == r.delivered
        assert all(w[i + 71 + 3*j] == r.written for j in range(c.gap + 1))
        yield r
        selector = r.written
        x, y, z, w = y, passes(y, 1), w, passes(w, 1)
        i += c.width


def probe(selector, script, n, index, value):
    """Diagnostic only. Change one written flag, then read subsequent selectors."""
    if not 0 <= index <= n or value not in (0, 1):
        raise ValueError("Choose a record in this sweep and a one-bit value.")
    x = seed(selector, script, base(script, n + 2))
    y = list(passes(x, index + 4))
    y[base(script, index) + 71] = value
    for k in range(index + 1, n + 2):
        y = passes(y, 1)
        j = base(script, k)
        yield y[j + 4], y[j + 71]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="*", help="Examples include 0101 and 1011/200")
    parser.add_argument("--selector", type=int, choices=(0, 1), default=0)
    parser.add_argument("--more", type=int, default=4, help="Extra automatic inverters")
    args = parser.parse_args()
    try:
        script = [parse(w) for w in args.records]
    except ValueError as e:
        parser.error(str(e))
    if args.more < 0 or len(script) + args.more == 0:
        parser.error("Choose a nonnegative extension and at least one record.")
    print("  record   base  cells  NAND OR  selector  written  delivered")
    for j, r in enumerate(sweep(args.selector, script, len(script) + args.more - 1)):
        print(f"{j:8d}{r.base:7d}  {text(r.cells)}{r.nand:6d}{r.disjunction:3d}"
              f"{r.selector:10d}{r.written:9d}{r.delivered:11d}")


if __name__ == "__main__":
    main()
