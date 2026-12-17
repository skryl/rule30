"""Single-site detection of a MARCH Triple record on an uninterrupted KEEP run."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.moving_reel.march_triple.moving_reel_march_triple import install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WIDTH = 87
WORDS = (
    0x1C6B3AD53E91C0619D6AEA, 0x2A68F75F4DD1C0619D6AEA,
    0x34A750D53E91C0619D6AEA, 0x5F82275F4DD1C0619D6AEA,
    0x067750D53E91C0619D6AEA, 0x1F82275F4DD1C0619D6AEA,
    0x6C7750D53E91C0619D6AEA, 0x25CF275F4DD1C0619D6AEA,
)
CODE = tuple(f"{v:087b}"[::-1] for v in WORDS)


def taps(s):
    return "".join(s[i] for i in (66, 70, 78, 86))


def exclude(word):
    """Enumerate all effective values of the hidden neighbouring column.

    At an unmasked cell the neighbour can be either bit. Earlier windows
    in the western field must repeat thirteen sites west after 26 ticks.
    """
    candidates = {0}
    for t in range(WIDTH-2, 25, -1):
        known = word >> t
        choices = (1,) if known & 1 else (0, 1)
        other = {2*r + b for r in candidates for b in choices}
        if t+14 <= WIDTH:
            candidates = set()
            for right in other:
                a, b = known, right
                for _ in range(13):
                    a, b = (a >> 1) ^ (a | b), a
                if (a ^ (word >> (t-26))) & 1:
                    continue
                if t+40 <= WIDTH and not known & 1 and ((b >> 26) ^ right) & 1:
                    continue
                candidates.add(right)
        else:
            candidates = other
        if not candidates:
            return t
    raise AssertionError("the observed column could occur in the western field")


class Reading(NamedTuple):
    backend: str
    site: int
    first: int
    complete: int
    taps: str
    nor: int


def replay(a, b, c, age, backend="auto", *, east="", fixed=False):
    if age < 0:
        raise ValueError("expected nonnegative age")
    row = install(a, b, c, age+2, east=east)
    k = 5+2*age
    site = 4-13*k
    if fixed:
        row = Row(row.data, row.start+26*age, row.left, row.right)
        site = -61
        assert tuple(row[26*age+i] for i in (26, 29, 32)) == (a, b, c)
    name, bits = sample(row, [(t, site, 1) for t in range(26*k+WIDTH)], backend)
    stream = "".join(bits)
    start, label = min((p, i) for i, w in enumerate(CODE) if (p := stream.find(w)) >= 0)
    assert (start, label) == (26*k, a+2*b+4*c)
    value = int(stream[start+67])
    assert value == (not (a or b or c))
    return Reading(name, site, start, start+WIDTH-1, taps(stream[start:]), value)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--age", type=int, default=8)
    cli.add_argument("--fixed", action="store_true")
    args = cli.parse_args()
    for j, word in enumerate(WORDS):
        print(j, "exclusion", exclude(word), replay(j & 1, j >> 1 & 1, j >> 2, args.age, fixed=args.fixed))
