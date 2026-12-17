"""Drive fixed Mirror stops by a pure spatially periodic Rule 30 row."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.penta.mirror.penta_mirror import COPY, GO, P, PRIOR, WAIT, Hit


SEED = 302793085
WIDTH = 29
PERIOD = 78474
MASK = (1 << WIDTH)-1


def rotate(y, distance):
    d = distance % WIDTH
    return ((y >> d) | (y << (WIDTH-d))) & MASK


def step(y):
    return rotate(y, -1) ^ (y | rotate(y, 1))


@lru_cache(maxsize=1)
def orbit():
    result, y = [], SEED
    while True:
        result.append(y)
        y = step(y)
        if y == SEED:
            return tuple(result)
        if len(result) >= PERIOD:
            raise ArithmeticError("missing oscillator return")


def face(y, i):
    return rotate(y, i-14)


class Panel(NamedTuple):
    mode: int
    on: int
    off: int


def panel(i, t, length, mode):
    a = orbit()
    return Panel(mode, face(a[t % PERIOD], i), face(a[(t+length) % PERIOD], i))


def install(D, N, count):
    """Return only the relevant part of the static panel field."""
    if D < 2 or D % 2 or N < 1 or count < 0:
        raise ValueError("need even D >= 2, positive N and nonnegative size")
    posts = {0: panel(0, 0, 8, WAIT)}
    for k in range(count):
        a, b = P*D*(N+k), P*k+8+k%2
        t, i = (a+b)//2, (a-b)//2
        posts[i] = panel(i, t, P+1-2*(k%2), PRIOR if k%2 else COPY)
    return posts


def gate(post, w):
    if w == post.on:
        return post.mode
    return GO if w == post.off else WAIT


def trace(posts, raw, end):
    """Only static references, the physical row and current mark drive motion."""
    y, x = SEED, 0
    for t in range(end+1):
        q = posts.get(x)
        signal = GO if q is None else gate(q, face(y, x))
        if signal == GO:
            x += 1
        elif signal in (COPY, PRIOR):
            sent = t-x-int(signal == PRIOR)
            yield Hit(t, x, sent, raw(sent), t+x)
        y = step(y)


def replay(D, N, bits):
    if not bits or set(bits)-{"0", "1"}:
        raise ValueError("need a binary sample string")
    def raw(t):
        k, residue = divmod(t, P)
        return int(bits[k]) ^ int(residue != 8) if k < len(bits) else 1
    posts = install(D, N, len(bits))
    end = P*D*(N+len(bits)-1)
    return list(trace(posts, raw, end))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="10011")
    parser.add_argument("--factor", type=int, default=2)
    parser.add_argument("--delay", type=int, default=1)
    args = parser.parse_args()
    print("row period", len(orbit()))
    for hit in replay(args.factor, args.delay, args.bits):
        print(hit)
