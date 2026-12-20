"""Two disjoint input masks in one 390-cell Rule 30 slot."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

from research.hidden_tile.overview.hidden_tile import TILES, WORDS


BASE = 0x1CA53F47294FD2CA53F4B294FD2CA53F47294FD2CA53F4B294FD1CA53F4
DATA = 3 << 180
QUERY = (TILES[1] ^ 0x2CAB4D4) * ((1 << 130) + (1 << 156))


def pattern(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a pair of bits")
    return BASE ^ (a*DATA) ^ (b*QUERY)


@cache
def slot(a, b):
    low = f"{pattern(a, b):0234b}"[::-1]
    return low + f"{TILES[0]:026b}"[::-1]*6


def install(f, g, w):
    """Install two operand streams and an unrelated western bit sequence."""
    if len(binary(f)) != len(binary(g)):
        raise ValueError("both operands need the same number of slots")
    lower = "".join(WORDS[0]+WORDS[int(b)]*2 for b in reversed(binary(w)))
    upper = "".join(slot(int(a), int(b)) for a, b in zip(f, g))
    return Row(lower+upper, 16-len(lower), WORDS[0][::-1], slot(0, 0))


def board(f, g, w):
    """Set one raw query bit per slot on a board prepared solely from g and w."""
    x = install("0"*len(binary(f)), g, w)

    def advance(bits, edge):
        n = len(bits)
        p = int((bits+edge[:4])[::-1], 2)
        for _ in range(2):
            p ^= p >> 1 | p >> 2
        return f"{p:0{n+4}b}"[::-1][:n]

    start = x.start+2
    data = list(advance(x.data, x.right))
    for k, a in enumerate(f):
        data[199+390*k-start] = a
    left = advance(x.left[::-1], x.left[::-1])[::-1]
    right = advance(x.right, x.right)
    return Row("".join(data), start, left, right)


def scatter(payload):
    """Put payload[k] at western relay position 16+34*k. Leave other bits zero."""
    return "0"*16 + ("0"*33).join(binary(payload))


@dataclass(frozen=True)
class Result:
    backend: str
    tick: int | None
    values: tuple[str, ...]
    flipped: str | None


def replay(f, g, w, *, backend="auto", diagnostic=False, direct=False):
    """Use the actual first detector hit to locate the two earlier samples."""
    x = board(f, g, w) if direct else install(f, g, w)
    through = (1289 if direct else 1291)+2652*max(0, len(f)-1)
    engine, t = first(x, "1100110", through, backend, site=2)
    if t is None:
        return Result(engine, None, (), None)
    windows = [(t-26, 15, 1), (t-16, 12, 1)]
    _, values = sample(x, windows, engine)
    changed = None
    if diagnostic:
        _, (changed,) = sample(x, windows[1:], engine, flip=(t-26, 15))
    return Result(engine, t, tuple(values), changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("f", help="first operand, address 0 first")
    parser.add_argument("g", help="second operand, address 0 first")
    parser.add_argument("w", help="one western payload bit per address")
    parser.add_argument("--diagnostic", action="store_true",
                        help="flip site 15 in a separate comparison run")
    parser.add_argument("--direct", action="store_true",
                        help="start with literal query pins at sites 199 + 390 k")
    args = parser.parse_args()
    r = replay(args.f, args.g, scatter(args.w), diagnostic=args.diagnostic, direct=args.direct)
    print(r.backend, "first detector match", r.tick)
    if r.tick is not None:
        print(f"site 15 at {r.tick-26}", r.values[0])
        print(f"site 12 at {r.tick-16}", r.values[1])
    if r.flipped is not None:
        print("site 12 after the diagnostic flip", r.flipped)
