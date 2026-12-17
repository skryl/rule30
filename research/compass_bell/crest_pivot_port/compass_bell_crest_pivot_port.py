"""Unedited seven-tick literal choices feeding the stationary six-zero detector."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.compass_bell.crest_pivot.compass_bell_crest_pivot import MARKER, due, stripe
from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.turn.hidden_tile_turn import _under, packet
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def bits(c):
    a, b = map(int, c)
    return f"{64+128*(1-b)+1024*a:014b}"[::-1]


@lru_cache(maxsize=4)
def dock(n, a, b):
    target = stripe(68*n, a, b) + WORDS[0]*(3*n)
    return _under(target, 69) + packet("I")


def parse(word):
    if len(binary(word)) < 3 or not len(word) % 2:
        raise ValueError("expected initial bit, final pair, then zero or more pairs")
    return (*map(int, word[:3]), [word[i:i+2] for i in range(3, len(word), 2)])


def load(word):
    s, a, b, cards = parse(word)
    k = len(cards)
    data = dock(8*k+80, a, b)
    for c in reversed(cards):
        data = _inverse(data, 7, "0003030".ljust(17, "0")) + bits(c)
    if len(data)+1 != 22925+2291*k:
        raise AssertionError("incorrect patch extent")
    return Row(data+str(s), 854+87*k-len(data), "01", WORDS[0])


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    states: str
    date: int
    contact: tuple[int, int, int]
    first: int | None
    interventions: int


def replay(word, backend="auto", all_flips=False):
    row = load(word)
    s, a, b, cards = parse(word)
    k = len(cards)
    j = 854+87*k
    date = 5509+551*k
    states = str(s)
    windows = []
    expected = []
    for i, c in enumerate(cards):
        windows.append((7*i, j-7*i-14, 15))
        expected.append(bits(c)+states[-1])
        states += c[int(states[-1])]
    windows.append((7*k, j-7*k-137, 138))
    expected.append(packet("I")+states[-1])
    positions = (-28, -21, -9)
    windows.extend((date, i, 1) for i in positions)
    machine, values = sample(row, windows, backend)
    contact = tuple(map(int, values[-3:]))
    if values[:-3] != expected or contact != (1-a, b, int(states[-1])):
        raise AssertionError(("incorrect physical selector", values, expected))

    def check(changes, left, right, sel, f=0):
        _, hit = first(row, MARKER, date+32, backend, site=-14, flips=changes)
        want = date+due(left, right, sel, f) if (left, right)[sel ^ f] else None
        if hit != want:
            raise AssertionError((word, changes, hit, want))
        if hit is None:
            lock = sample(row, [(date+32, -32, 19)], backend, flips=changes)[1][0]
            if lock != "10"*9+"1":
                raise AssertionError(("missing lock", changes, lock))
        return hit

    hit = check((), a, b, int(states[-1]))
    count = 0
    if all_flips:
        for i, c in enumerate(cards):
            x = j-7*i
            sites = (x-4, x-7, x)
            for l, r, f in product((0, 1), repeat=3):
                if not l | r | f:
                    continue
                changes = tuple((7*i, p) for p, q in zip(sites, (l, r, f)) if q)
                v = (int(c[0]) ^ l, int(c[1]) ^ r)[int(states[i]) ^ f]
                rest = str(v)
                for d in cards[i+1:]:
                    rest += d[int(rest[-1])]
                watch = [(7*t, j-7*t, 1) for t in range(i+1, k+1)]
                _, actual = sample(row, watch, backend, flips=changes)
                if "".join(actual) != rest:
                    raise AssertionError(("incorrect propagation", i, changes, rest, actual))
                check(changes, a, b, int(rest[-1]))
                count += 1
        for l, r, f in product((0, 1), repeat=3):
            if l | r | f:
                changes = tuple((date, p) for p, q in zip(positions, (l, r, f)) if q)
                check(changes, a ^ l, b ^ r, int(states[-1]), f)
                count += 1
    return Result(machine, len(row.data), states, date, contact, hit, count)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="selector, terminal pair, then successive instruction pairs")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all-flips", action="store_true")
    print(replay(**vars(parser.parse_args())))
