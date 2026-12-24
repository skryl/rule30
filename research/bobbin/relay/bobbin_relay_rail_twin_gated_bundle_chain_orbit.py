"""Two counts and an indefinitely repeated comparison on one finite patch.

Only the front prefix and the number of positive western records depend
on the input. There is no depth parameter in either encoder. All observations
are forward samples of unedited Rule 30 evolution.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin import WIDTH, records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import ADAPTER
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_reread import GUARD
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import SELECTOR, SIZE
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import STEM
from research.bobbin.relay.bobbin_relay_rail_twin_race import PLUS
from research.bobbin.relay.bobbin_relay_rail_twin_stage import (
    BEFORE, H, HEAD, SECOND, _prepare, program,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SPAN = 21796
SUFFIX = (
    0x18586bb426b69601de27abb3c9361171d830b0d7684d7f4b1026a65133e5eedf70ec18,
    0x18586bb426b69601de27abb3c9361171d830b0d7684d7f4b1026a65133e5eedf70efe1,
)


@lru_cache(maxsize=2)
def slab(positive):
    """Return one complete record in increasing physical site order."""
    if positive not in (0, 1):
        raise ValueError("expected a rear sign")
    pieces = [(STEM, 130), (SUFFIX[positive], 277), (PLUS, 713),
              (GUARD[0], 195), (ADAPTER, 635)]
    pieces += [(SELECTOR, SIZE)]*4 + [(records()[2], WIDTH)] + [(SECOND, 3493)]*3
    word = "".join(f"{x:0{width}b}" for x, width in reversed(pieces))
    if len(word) != SPAN:
        raise RuntimeError("inconsistent slab width")
    return word


def _prefix(b, k, m, depth, bias):
    # The input compiler's inverse phases cancel in the aligned row.
    # Compute its first n rays with the ordinary moving-frame rule.
    raw, width = program(k, m+3)
    n = width + H
    block = _prepare(BEFORE, raw | STEM << width, width + 130)
    x = (HEAD ^ (b << 11)) | (block << H)
    mask = (1 << n) - 1
    for _ in range(13+15*(bias-depth-90)):
        x = (x ^ (x << 1 | x << 2)) & mask
    return f"{x:0{n}b}"


def _row(prefix, j):
    return Row(slab(1)*j + prefix, 408-SPAN*j, slab(0)[::-1])


def encode(i, j):
    """Orbit.encode in Lean. Both inputs are arbitrary naturals."""
    if min(i, j) < 0:
        raise ValueError("negative input")
    size = max(i, j)
    prefix = _prefix(1, 50*(i+j), 41*(2*size-i-j),
                     2460*size + 10 - 80*i - 81*j, 15498*size + 634)
    return _row(prefix, j)


@lru_cache(maxsize=2)
def compact(b):
    """Smaller examples carrying (1,1+b)."""
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return _row(_prefix(b, 1, 0, 31, 786), 1+b)


def debit(r):
    if r < 0:
        raise ValueError("negative stage")
    return 780+14865*r, 68-6931*r


def probe(r, z):
    if min(r, z) < 0:
        raise ValueError("negative stage or reading")
    return 780+14850*r+15*z, 68-6946*r+15*z


class Visit(NamedTuple):
    front: int
    rear_positive: int
    debit: int
    changed_zero: int | None


def observe(row, stages, bound, *, backend="auto"):
    """Read a finite prefix of the trace. bound limits the first count.

    Only the first refused debit has a proved interpretation. The count
    and sign remain readable thereafter. No sample modifies the row.
    """
    if stages < 1 or bound < 0:
        raise ValueError("need a positive stage count and nonnegative front bound")
    queries = set()
    for r in range(stages):
        t, x = debit(r)
        queries.update([(t, x), (t+16, x+15)])
        for z in range(bound+r+2):
            t, x = probe(r, z)
            queries.update([(t, x), (t+5, x+6)])
    requests = sorted(queries)
    engine, data = sample(row, [(t, x, 1) for t, x in requests], backend)
    bits = dict(zip(requests, map(int, data)))
    out, accepted = [], True
    for r in range(stages):
        z = next((k for k in range(bound+r+2) if not bits[probe(r, k)]), None)
        if z is None:
            raise ValueError("front exceeds the sample budget")
        t, x = probe(r, z)
        mark = bits[t+5, x+6]
        t, x = debit(r)
        pay = bits[t, x]
        accepted = accepted and pay
        out.append(Visit(z+mark-1, mark, pay, bits[t+16, x+15] if accepted else None))
    return engine, tuple(out)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("stages", type=int)
    args = parser.parse_args()
    engine, visits = observe(compact(args.b), args.stages, 1)
    print(engine)
    for r, visit in enumerate(visits):
        print(r, debit(r), visit)


if __name__ == "__main__":
    main()
