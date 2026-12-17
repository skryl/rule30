"""Replay neighboring second-layer Rule 110 outputs in a finite Rule 30 patch."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import SHIFT, TICKS, lower, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.moving_reel.overview.moving_reel import BRIDGE, GUARD, rule, station
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


def rail(a, b, c):
    return word(0xD5, 12) + word(BRIDGE, 78) + station(a, b, c, 1) + word(GUARD, 50)


def touch(fn):
    return tuple((i & 6) + fn(i & 1) for i in range(8))


ADVANCE = tuple(2*(i & 3) + (110 >> i & 1) for i in range(8))


def block(a, b, c):
    """Each table depends on at most one raw letter. No Rule 110 run in the loader."""
    return (touch(lambda z: a), touch(lambda z: z | (1-c)),
            touch(lambda z: z & b), touch(lambda z: z ^ c), ADVANCE)


@lru_cache(maxsize=1)
def pairs():
    x = int(rail(0, 0, 0)[::-1], 2)
    return tuple(_evolve(x, t) & 3 for t in range(80))


@lru_cache(maxsize=8)
def continuation(triples, backend):
    fs = tuple(f for triple in triples for f in block(*triple))
    return preload(lower(fs, backend), 80, pairs(), backend)


def board(triples, backend="auto"):
    tape = continuation(tuple(triples[1:]), backend)
    return Row(tape+rail(*triples[0]), -114-len(tape))


def neighboring(bits):
    if len(bits) < 5 or set(bits)-{"0", "1"}:
        raise ValueError("supply at least five binary symbols")
    return tuple(tuple(map(int, bits[j:j+3])) for j in range(len(bits)-2))


def replay(triples, backend="auto", diagnostic=False):
    row = board(triples, backend)
    values = [rule(*triple) for triple in triples]
    windows = [(11, -1, 1)]
    expected = [str(values[0])]
    values[0] ^= int(diagnostic)

    def expect(n, i):
        p = packet(i)
        windows.append((80+TICKS*n, -34+SHIFT*n, len(p)))
        expected.append(p)

    expect(0, 5+2*values[0])
    for k in range(len(values)-2):
        a, b, c = values[k:k+3]
        expect(9+5*k, 4*a+2*b+c)
        expect(10+5*k, 4*b+2*c+rule(a, b, c))
    mode, raw = sample(row, windows, backend, flip=(11, -1) if diagnostic else None)
    if raw != expected:
        raise AssertionError(next((w, p, q) for w, p, q in zip(windows, raw, expected)
                                  if p != q))
    return mode, "".join(map(str, values)), "".join(p[7] for p in raw[3::2])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    print(*replay(neighboring(args.bits), args.backend, args.diagnostic))


if __name__ == "__main__":
    main()
