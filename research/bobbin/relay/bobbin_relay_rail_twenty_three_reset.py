"""A finite period-23 to period-two converter on the moving memory array.

The all-distance guarantee uses the whole 1281-site interval. A second
mode tries a literal single bit. It can certify the first threshold for
a finite list of tiles without assuming that bit suffices at all distances.
"""
from argparse import ArgumentParser
from collections import deque

from research.bobbin.relay.bobbin_relay_rail_fifteen import cross, masks
from research.bobbin.relay.bobbin_relay_rail_twenty_three import _key
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import (
    CLOCK, EAST, alarm, board, decode,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WIDTH = 1281
BITS = 0x1566662405713799833646FDA04B9D78449E88D261417B874AD557939106B6E4629B0EFE1369A8B9F5848E08F8BA1918EEC7AD0DF3162FE1E698B5B6E5546576021DEFD8BF498266EBB1D5B96A600E9C35349F309949A566F950A77203FDD9B129A178BD36EDE5439C5D8A9A60380180AE61264F5609F60A2B87C0BC5D1BF9DA0B9B8EAF63419C1689DC01DB80BDF3B06459357D767BF31563181FC4C215A8326


def search() -> tuple[int, int]:
    """Breadth-first search on closed 46-tick trit profiles up to rotation.

    Stop at a two-periodic profile with the latest two trits 1 and 2
    in either order. One extra opposite bit exposes two actual alternating
    raw columns. No claims are made about other clock periods.
    """
    a, b = masks(CLOCK[::-1]*2)
    todo = deque([(a, b, 0, 0)])
    visited = {_key(a, b, False)}
    while todo:
        a, b, word, n = todo.popleft()
        for x in (0, 1):
            c, d = cross(a, b, x, 46)
            if c == (1 << 46)-1 and d in (((1 << 46)-1)//3, 2*((1 << 46)-1)//3):
                return n+2, word | x << n | (1-x) << (n+1)
            if c.bit_count() & 1:
                continue
            key = _key(c, d, False)
            if key not in visited:
                visited.add(key)
                todo.append((c, d, word | x << n, n+1))
    raise ValueError("no alternating output found")


def cut(k: int) -> int:
    """Western site of the converter, inclusive."""
    if k < 0:
        raise ValueError("negative delay parameter")
    return 299*(k+5)-WIDTH


def patch(k: int, data: str, r: int = WIDTH) -> Row:
    """Install the westernmost r cells, leaving both exteriors unchanged."""
    if not 0 <= r <= WIDTH:
        raise ValueError("invalid patch length")
    start = cut(k)
    row = board(data)
    east = EAST*(k+5)
    install = f"{BITS:0{WIDTH}b}"[:r]
    return Row(row.data + east[:start] + install + east[start+r:],
               row.start, row.left, row.right)


def arrivals(row: Row, count: int, through: int, *, backend="auto"):
    """Observe all tiles on one forward orbit. Missing entries remain None."""
    if count < 1 or through < 0:
        raise ValueError("invalid count or time")
    scan = ((t, t-372*i-179, 9) for t in range(through+1) for i in range(count))
    engine, words = sample(row, scan, backend)
    result = [None]*count
    for n, word in enumerate(words):
        t, i = divmod(n, count)
        if result[i] is None and alarm(int(word, 2)):
            result[i] = (t, word, *decode(int(word, 2)))
    return engine, result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="010")
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--tiles", type=int, default=6)
    parser.add_argument("--through", type=int, default=2200)
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    if args.search:
        n, w = search()
        print(f"width {n}, exact converter {w == BITS}")
    for r in (WIDTH, 1):
        row = patch(args.delay, args.data, r)
        engine, events = arrivals(row, args.tiles, args.through)
        lo = cut(args.delay)
        print(f"installed interval [{lo},{lo+r}), {engine}")
        for i, event in enumerate(events):
            if event is None:
                print(f"tile {i}, no event through {args.through}")
            else:
                t, word, b, d = event
                print(f"tile {i}, first at {t}, word {word}, nominal bit {b}, phase {d}")


if __name__ == "__main__":
    main()
