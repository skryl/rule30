"""A live count tests a previously written cell at arbitrary storage rank.

The selector and data are single-site inputs on one fixed blank-backed
row. No cell changes or external commands occur during the replay.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal import controller
from research.track.spool.spindle_portal_cadence import WALL


@lru_cache(maxsize=64)
def distance(rank: int, backend="auto") -> int:
    """Compute the geometry once, independently of all input bits."""
    if rank < 0:
        raise ValueError("expected a nonnegative rank")
    t = 15 << rank
    row = Row("11", -2, "0", f"{WALL:031b}"[::-1])
    _, (cells,) = sample(row, [(t, -2-t, 2*t)], backend)
    return cells[::-1].index("1")+1


@dataclass(frozen=True)
class Layout:
    rank: int
    visits: int
    dist: int
    delay: int
    fixed: str

    @property
    def ray(self) -> int:
        return -2-self.dist

    @property
    def end(self) -> int:
        return self.delay+(15 << self.rank)*self.visits

    @property
    def target(self) -> int:
        return self.ray-int(self.dist % 2 == 0)

    def load(self, selector: int, data: int) -> Row:
        if selector not in (0, 1) or data not in (0, 1):
            raise ValueError("expected two binary inputs")
        s = self.fixed
        bits = s[0]+str(int(s[1]) ^ data)+s[2:]+str(int(selector))
        return Row(bits, self.ray-1, "0", "0")


@lru_cache(maxsize=32)
def layout(rank: int, visits: int, backend="auto") -> Layout:
    """Install a shared script, with visits=m+1 in the Lean statements."""
    if rank < 0 or visits <= 0:
        raise ValueError("expected a nonnegative rank and positive visit count")
    dist = distance(rank, backend)
    n = visits << rank
    c = controller("1?+"+"1"*(n-1))
    c.append(3, dist+3, "")
    if c.width != 2562+713*n+dist or c.depth != 1774+495*n:
        raise ArithmeticError("unexpected compiled layout")
    return Layout(rank, visits, dist, c.depth, f"{c.word:0{c.width}b}")


@dataclass(frozen=True)
class Trace:
    engine: str
    history: tuple[tuple[int, int], ...]
    selected: int
    emitted: int
    prior: int
    output: int
    date: int
    site: int


def replay(board: Layout, selector: int, data: int, backend="auto") -> Trace:
    """Sample the previous rank writes, the terminal control and actual output."""
    row = board.load(selector, data)
    x, d, end = board.ray, board.dist, board.end
    t = end+d//2+2
    queries = []
    for k in range(board.visits):
        start = board.delay+(15 << board.rank)*k
        w = start+(d+1)//2
        queries.extend(((start, start+x, 1), (w, w+x, 1)))
    queries.extend(((end, end+x, 1), (end+1, end, 1),
                    (t-1, t-1+board.target, 1), (t, t+board.target, 1)))
    engine, cells = sample(row, queries, backend)
    h = tuple((int(a), int(b)) for a, b in zip(cells[:-4:2], cells[1:-4:2]))
    return Trace(engine, h, *map(int, cells[-4:]), t, t+board.target)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=2)
    parser.add_argument("--visits", type=int, default=2)
    args = parser.parse_args()
    board = layout(args.rank, args.visits)
    print(f"rank {args.rank} at ray {board.ray}, target {board.target}, "
          f"{len(board.fixed)+1:,} initial sites")
    print("selector data   earlier reads/writes    stored control prior output")
    for a, b in product(range(2), repeat=2):
        t = replay(board, a, b)
        h = " ".join(f"{old}>{new}" for old, new in t.history)
        print(f"   {a}      {b}     {h:24}   {t.selected}       {t.emitted}       {t.prior}      {t.output}")
    print(f"{t.engine}, output at tick {t.date:,}, site {t.site:,}")


if __name__ == "__main__":
    main()
