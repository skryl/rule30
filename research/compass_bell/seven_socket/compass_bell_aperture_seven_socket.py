"""Two literal defects collide. A physical cutoff selects the earlier singles."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.compass_bell.seven.compass_bell_aperture_seven import WALL
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD, line
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def inverse(q, byte):
    a, b = q % 2, q // 2
    result = 0
    for i in range(8):
        result |= a << i
        a, b = ((byte >> i) & 1) ^ (a | b), a
    return a+2*b, result


TABLE = [[inverse(q, x) for x in range(256)] for q in range(4)]


@lru_cache(maxsize=4)
def rail(size):
    data = bytearray([85])*((6*size+7)//8)
    for t in reversed(range(size)):
        q = int(t % 7 != 0)
        for i, x in enumerate(data):
            q, data[i] = TABLE[q][x]
    return "".join(f"{x:08b}"[::-1] for x in data)[:6*size][::-1]


def encode(n, a, b, *, raw=False):
    if n < 0:
        raise ValueError("negative distance")
    head = "" if raw else rail(1912+70*n)
    stop = 15*n+182
    bits = [str(line(0, i)) for i in range(1, stop+1)]
    bits[-31], bits[-1] = str(1-int(a)), str(1-int(b))
    return Row(head+"".join(bits), 1-len(head), WALL if raw else "10", PERIOD[2:]+PERIOD[:2])


def replay(n, a, b, *, raw=False, backend="auto"):
    row = encode(n, a, b, raw=raw)
    limit = 3550+70*n
    _, values = sample(row, [(i, 0, 2) for i in range(limit+1)], backend)
    first = next((t for t, x in enumerate(values) if x == "01"), None)
    want = {(1, 0): 1771, (0, 1): 1911, (1, 1): 3549 if raw else None}.get((a, b))
    if first != (None if want is None else want+70*n):
        raise AssertionError((a, b, raw, first, want))
    return first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=0)
    args = parser.parse_args()
    for a, b in product(range(2), repeat=2):
        print(a, b, "open", replay(args.n, a, b, raw=True), "scheduled", replay(args.n, a, b))
