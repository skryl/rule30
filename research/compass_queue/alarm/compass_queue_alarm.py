"""False alarms at absolute sites of Queue's one-rule nonhalting inputs.

Find a witness for a short candidate alarm without evolving enormous initial
patches. Optional replay constructs the actual Queue seed and samples ordinary
Rule 30 windows. Full replay can be expensive for distant sites or long tapes.
"""

import argparse
from array import array
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary, words


PROGRAM = Program(("1",))
PERIOD = 1 << 20
CATALOG = tuple(w for w in words(5) if len(w) != 4 and "1" in w) + ("000001",)


@dataclass(frozen=True)
class Witness:
    word: str
    tick: int
    site: int
    vertical: bool
    pattern: str


def stamp(word):
    return 64 * (body(word) + 1) + 1


def _left(site):
    # Move the queried site into the verified interval using the eight-tick
    # return of the left-moving strip. Use the raw seed's left frame here.
    delay = 8 * max(0, (-898 - site) // 8)
    base = site + delay
    x = 15
    for _ in range(449):
        x = (x << 2) ^ ((x << 1) | x)
    rows = []
    for t in range(209):
        j = 898 + base + t
        rows.append((x >> j if j >= 0 else x << -j) & 15)
        x = (x << 2) ^ ((x << 1) | x)
    for t in range(206):
        yield "1", t + delay, False, rows[t]
        yield "1", t + delay, True, sum((rows[t+r] & 1) << r for r in range(4))


@lru_cache(maxsize=1)
def _period():
    # Scalar replay on 47 right-moving diagonals, independent of the
    # bit-parallel column certificate. The high four bits form the raw seed.
    x = 15 << 43
    states = array("Q")
    for _ in range(PERIOD):
        states.append(x)
        x ^= (x >> 1) | (x >> 2)
    if x != states[0]:
        raise AssertionError("right frame failed to close")
    return states


def _right(site):
    states = _period()
    u = site - 6
    for word in CATALOG:
        age = stamp(word)
        for n in range(47):
            t = u + n
            x = states[(age + t + 3) % PERIOD]
            yield word, t + 3, False, (x >> (46 - n)) & 15
            data = sum(((states[(age + t + r) % PERIOD] >> (49 - n - r)) & 1) << r
                       for r in range(4))
            yield word, t, True, data


def cover(site):
    """Return all 32 (orientation, four-bit word) witnesses at one site."""
    hits = {}
    for word, tick, vertical, data in (_left if site < 6 else _right)(site):
        bits = f"{data:04b}"[::-1]
        hits.setdefault((vertical, bits), Witness(word, tick, site, vertical, bits))
        if len(hits) == 32:
            return hits
    raise AssertionError("incomplete coverage")


def witness(site, pattern, vertical=False):
    """Bits are ordered by increasing time or increasing position."""
    if not 1 <= len(binary(pattern)) <= 4:
        raise ValueError("the short alarm certificate covers lengths 1 through 4")
    hit = cover(site)[vertical, pattern.ljust(4, "0")]
    return Witness(hit.word, hit.tick, site, vertical, pattern)


def replay(hit, backend="auto"):
    """Compile the finite patch and verify a literal fixed-site observation."""
    if "1" not in hit.word:
        raise ValueError("expected a nonhalting tape")
    row = encode(PROGRAM, hit.word, backend)
    if hit.vertical:
        windows = [(hit.tick + r, hit.site, 1) for r in range(len(hit.pattern))]
    else:
        windows = [(hit.tick, hit.site, len(hit.pattern))]
    name, raw = sample(row, windows, backend)
    if "".join(raw) != hit.pattern:
        raise AssertionError("replay differs from certificate")
    return name


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("site", type=int)
    parser.add_argument("pattern")
    parser.add_argument("--time", action="store_true", help="read consecutive ticks")
    parser.add_argument("--replay", action="store_true",
                        help="also evolve the entire patch and sample the light cone")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    hit = witness(args.site, args.pattern, args.time)
    print(hit)
    if args.replay:
        print("verified", replay(hit, args.backend))
