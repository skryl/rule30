"""Read an unbounded delay as a persistent bit at one fixed site."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow import hidden_tile_follow_unary as unary


@cache
def station():
    # Listed outward from site -1195. The rightmost section is a hold.
    result = []
    for n in range(34):
        p = (31+32*n)%34
        op = "HN"[n%2]
        result.append(f"{unary.fields(op)[p]:03789b}{phase.layers(1)[(p+19)%34]:01194b}")
    return "".join(result)


def encode(word):
    return "".join(bit*73+"1"*13+"0"*33 for bit in binary(word))


def install(a, b):
    if len(a) != len(b):
        raise ValueError("equal vector lengths required")
    data = phase.install(encode(a), encode(b))
    read = f"{phase.layers(1)[18]:01194b}"[::-1]
    return Row(read+data.data, -1194, station(), "0")


@dataclass(frozen=True)
class Report:
    engine: str
    ticks: int
    initial: str
    samples: int
    result: int
    later: tuple[int, ...]


MARKS = tuple(f"{q:017b}"[::-1] for q in (26882, 95575))


def replay(a, b, *, returns=3, backend="auto", flip=False):
    if returns < 0:
        raise ValueError("nonnegative number of returns required")
    row = install(a, b)
    # Check every tick with the same two local patterns. The budget
    # depends only on the input size. Neither detector uses a clock.
    found = []
    for bit, word in enumerate(MARKS):
        engine, hit = first(row, word, 500+9966*208*len(a), backend, site=-175)
        if hit is not None:
            found.append((hit, bit, word))
    if not found:
        raise AssertionError("no matching marker")
    t, result, pair = min(found)
    dot = sum(int(x) & int(y) for x, y in zip(a, b, strict=True))
    if t != 500+9966*(208*len(a)-dot) or result != 1-(dot%2):
        raise AssertionError(("wrong delay or register", t, result, dot))
    suffix = [(t+7484*n, -175-2482*n, 1) for n in range(1, returns+1)]
    later = ()
    if suffix:
        _, bits = sample(row, suffix, backend, flip=(t, -175) if flip else None)
        later = tuple(map(int, bits))
        if later != tuple(result ^ int(flip) ^ (n%2) for n in range(1, returns+1)):
            raise AssertionError(("continuation", later))
    return Report(engine, t, pair, t+1, result, later)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("--returns", type=int, default=3)
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    print(replay(args.a, args.b, returns=args.returns, flip=args.flip))
