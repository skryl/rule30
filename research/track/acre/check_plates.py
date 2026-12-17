"""Recreate the 223-bit neighborhoods from the original five-state medium.

Only the western profile and the two 19-bit commands are input data.
No source computation or desired tape is used to reconstruct the flanks.
"""

from argparse import ArgumentParser
from functools import lru_cache
import re

from research import REPO_ROOT
from research.track.acre.track_acre import index, plates


def certificates(stem):
    return (REPO_ROOT / "Rule30" / f"{stem}.lean").read_text()


def constant(stem, label):
    text = certificates(stem)
    match = re.search(r"def "+label+r" : Nat :=\s*(0x[0-9a-f]+)", text)
    if not match:
        raise ValueError(f"{label} missing in {stem}")
    return int(match[1], 16)


HEAD = constant("TwoFeedbackFiveDwell", "head")
CYCLE = constant("RecurrentGround", "ring")
DOUBLE = CYCLE << 12238 | CYCLE


def profile(start, width):
    """Return low-to-high spatial bits, cut at the east boundary zero."""
    if start+width <= -873:
        return (DOUBLE >> ((start+180) % 12238)) & ((1 << width)-1)
    out = 0
    for j in range(width):
        k = start+j
        if k < -873:
            out |= ((CYCLE >> ((k+180) % 12238)) & 1) << j
        elif k < 0:
            out |= ((HEAD >> (k+873)) & 1) << j
    return out


def advance(x, n):
    """Keep the left edge of the shrinking cone as bit zero."""
    for _ in range(n):
        x ^= (x >> 1) | (x >> 2)
    return x


@lru_cache(maxsize=12238)
def inverse(east):
    """Invert four cells of one 39-tick return by a 16-value lookup."""
    preimages = [None]*16
    for bits in range(16):
        r = advance((east << 4) | bits, 39) & 15
        if preimages[r] is not None:
            raise AssertionError("lost left permutivity")
        preimages[r] = bits
    return tuple(preimages)


def states(limit):
    a, b = 140453 >> 15, 402597 >> 15
    yield a, b
    for m in range(1, limit+1):
        lookup = inverse(profile(-57*m, 78))
        a, b = lookup[a], lookup[b]
        yield a, b


def pair(i, states_at_m):
    east = profile(-57*5*index(i), 219)
    return tuple((east << 4) | x for x in states_at_m)


def verify(*, long=False):
    """Rebuild both certificate tables. Optionally visit group 2 independently."""
    prefix = sum(profile(-57*m, 78) << (78*(m-1)) for m in range(1, 17))
    if prefix != constant("TrackAcreFragments", "transient"):
        raise AssertionError("bad transient")
    values = list(states(290))
    for path in zip(*values):
        bits = sum(q << (4*m) for m, q in enumerate(path))
        if hex(bits) not in certificates("TrackAcreSteps"):
            raise AssertionError("bad inverse certificate")
    masks = []
    for i in (0, 1):
        for a, q in enumerate(pair(i, values[5*index(i)])):
            if hex(q) not in certificates("TrackAcreWide"):
                raise AssertionError("bad plate neighborhood")
            x, y = advance(q, 41), advance(q, 45)
            raw = tuple("".join(str(((x if t == 40 else y) >> (j+3-t)) & 1)
                                for t, j in bank) for bank in plates(i, 0))
            expected = (("10000000", "00000000", "001000000000", "000000000000") if a == 0
                        else ("01000000", "01000000", "000100000000", "000100000000"))
            if raw != expected:
                raise AssertionError(("plate mismatch", i, a, raw))
            masks.append(q)
    if long:
        for last in states(5*index(2)):
            pass
        if pair(2, last) != tuple(masks[2:]):
            raise AssertionError("third pair does not repeat the second")
    return tuple(masks)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true", help="run through the third address")
    args = parser.parse_args()
    for q in verify(long=args.long):
        print(hex(q))
    if args.long:
        print("direct third pair confirmed at", 5*index(2), "inverse steps")
