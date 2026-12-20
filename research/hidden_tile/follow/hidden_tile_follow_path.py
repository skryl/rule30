"""Two serial address calculations with a stationary 17-bit receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import binary
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge import install as converter
from research.hidden_tile.follow.hidden_tile_follow_phase import SPAN, layers


WORDS = tuple(f"{p:017b}"[::-1] for p in (26882, 95575))
SITE = -247


@dataclass(frozen=True)
class Block:
    a: str
    b: str
    payload: str

    def __post_init__(self):
        size = len(binary(self.a))
        if len(binary(self.b)) != size or len(binary(self.payload)) != size+1:
            raise ValueError("each record requires two m-bit operands and m+1 payload bits")

    def side(self, front):
        for a, b in zip(map(int, self.a), map(int, self.b)):
            command = [a, 1-a, 1, 1-b, b] if front else [1-a, a, b, 1-b]
            yield from (command+[0, 0])*59
            yield from ((1, 0, 0) if front else (0, 0))

    def commands(self):
        yield from self.side(True)
        for d in map(int, self.payload):
            yield from (1-d, d, 1, 1, 0, 1, 0, 0)
        yield from self.side(False)
        yield from (1, 0, 0, 1, 0, 0)


def expand(f, m):
    if not binary(f):
        return ""
    return "0"*(300*m)+("0"*(549*m+9)).join(f)


@cache
def plate(b, phase):
    return f"{layers(b)[phase]:0{SPAN[b]}b}"[::-1]


def install(f, g, blocks):
    """Set disjoint query, input and payload fields. No dots or addresses evaluated."""
    n = len(binary(f))
    if n != len(binary(g)) or n != len(blocks):
        raise ValueError("supply one record per query slot")
    m = len(blocks[0].a) if n else 0
    if any(len(b.a) != m for b in blocks):
        raise ValueError("all records must have the same number of columns")
    code = [bit for b in blocks for bit in b.commands()]
    code.extend([0]*((-n*(480*m+8)) % 796))
    phase = lambda k: (22+13*k) % 34
    west = "".join(plate(b, phase(k)) for k, b in reversed(list(enumerate(code))))
    left = "".join(plate(1, phase(len(code)+k))[::-1] for k in range(34))
    return converter(expand(f, m), expand(g, m), western=west, left=left)


@dataclass(frozen=True)
class Reply:
    backend: str
    tick: int | None
    bit: str | None
    later: str | None
    flipped: str | None


def replay(f, g, blocks, *, backend="auto", diagnostic=False):
    x = install(f, g, blocks)
    n = len(blocks)
    m = len(blocks[0].a) if n else 0
    last = 3653+411738*m+(759960*m+13860)*max(0, n-1)+8124*m
    if backend == "auto" and not EXE.is_file() and last > 20000:
        raise RuntimeError("build orbit_fast before running a large table")
    wins = []
    for word in WORDS:
        engine, t = first(x, word, last, backend, site=SITE)
        if t is not None:
            wins.append((t, word[0]))
            last = t
    if not wins:
        return Reply(engine, None, None, None, None)
    t, d = min(wins)
    windows = [(t+383, -383, 1)]
    _, (later,) = sample(x, windows, engine)
    changed = None
    if diagnostic:
        _, (changed,) = sample(x, windows, engine, flip=(t, SITE))
    return Reply(engine, t, d, later, changed)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("f")
    p.add_argument("g")
    p.add_argument("rows", nargs="+", help="A,B,P with |A| = |B| and |P| = |A|+1")
    p.add_argument("--diagnostic", action="store_true", help="flip the reported bit on a second orbit")
    args = p.parse_args()
    blocks = [Block(*item.split(",")) for item in args.rows]
    print(replay(args.f, args.g, blocks, diagnostic=args.diagnostic))
