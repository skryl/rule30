"""Check a forbidden-word certificate for the 533-site Canal plate.

The checks here use the four inference rules in CompassQueueFlareCoastRules.
This standalone replay has no Lean dependency. The search and its pruning
algorithm are outside the verification path.
"""
from argparse import ArgumentParser
from pathlib import Path
from struct import Struct

from research.watch_head_canal.overview.watch_head_canal import WALL

ENTRY = Struct("<10iQQ")
B = tuple(int(WALL[-j]) for j in range(533))


def possible(phase, z):
    """Tests imposed by the two columns to the west at t and t+1."""
    return ((B[phase-1] or z & 1 == B[phase])
            and bool(z & 3) == bool(B[phase] or B[(phase+1) % 533]))


def predecessor(z, w, outside):
    y = outside
    for j in reversed(range(w)):
        y = y*2+((z >> j & 1) ^ bool(y & 3))
    return y

def verify(data):
    """Check every proof link in order. Return the two uniform margins."""
    if not data or len(data) % ENTRY.size:
        raise ValueError("incomplete certificate")
    for i in range(533):
        if B[i-40] != B[i] ^ (B[(i+1) % 533] | B[(i+2) % 533]):
            raise ValueError("plate does not advance")
    facts = []
    roots = {}
    for n, row in enumerate(ENTRY.iter_unpack(data)):
        _, phase, width, op, left, right, a, b, c, d, lo, hi = row
        z = lo | hi << 64
        if (not 0 <= phase < 533 or not 1 <= width <= 69 or z >= 1 << width
                or min(left, right) < 0):
            raise ValueError(f"invalid parameters at {n}")

        def require(j, offset, w, bits):
            if not 0 <= j < n:
                raise ValueError(f"invalid link from {n} to {j}")
            i, k, u, v, word = facts[j]
            if (i != (phase-40*offset) % 533 or k > w or
                    u > left+offset or v > right-offset or word != bits % (1 << k)):
                raise ValueError(f"bad implication from child {j} to parent {n}")

        if op == 0:
            if width != 2 or right < 1 or possible(phase, z):
                raise ValueError(f"unsupported guard at {n}")
        elif op == 1:
            for bit, j in enumerate((a, b)):
                require(j, 0, width+1, z | bit << width)
        elif op == 2:
            for pair, j in enumerate((a, b, c, d)):
                y = z | pair << width
                require(j, 1, width, y ^ (y >> 1 | y >> 2))
        elif op == 3:
            for pair, j in enumerate((a, b, c, d)):
                y = predecessor(z, width, pair)
                if y >> width != pair or (y ^ (y >> 1 | y >> 2)) % (1 << width) != z:
                    raise ValueError(f"bad inverse at {n}")
                require(j, -1, width+2, y)
        else:
            raise ValueError(f"invalid rule at {n}")
        facts.append((phase, width, left, right, z))
        if width == 1 and z != B[phase]:
            roots[phase] = left, right
    if len(roots) != 533:
        raise ValueError("missing phase")
    return tuple(map(max, zip(*roots.values())))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    data = parser.parse_args().certificate.read_bytes()
    print(len(data)//ENTRY.size, "nodes, 533 roots, before/after", verify(data))
