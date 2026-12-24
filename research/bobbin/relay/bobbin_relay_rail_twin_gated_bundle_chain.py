"""Repeated live tests of both retained trains on one finite initial patch.

Inverse scans here only compile the initial patch. Every reported value
comes from an ordinary forward Rule 30 cell. Each level admits another
test, at a cost of 21,796 extra cells in the finite initial patch.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_twin import WIDTH, records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import (
    START, _adapter, exact as first, launch as initial,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_reread import OFFSET, _records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import SELECTOR, SIZE
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import RAW, STEM
from research.bobbin.relay.bobbin_relay_rail_twin_stage import SECOND
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SPAN = 21796
PREPARE = 2715
GAIN = 1172


def extend(row):
    """A fixed adapter. This code never queries a logical register."""
    width = len(row.data)
    x = int(row.data, 2)
    mask = (1 << width) - 1
    for _ in range(28):
        x = (x ^ (x << 1 | x << 2)) & mask
    # Literal records at the common tick-28 phase, followed by the next stem.
    for bits, size in [(SELECTOR, SIZE)]*4 + [(records()[2], WIDTH)] + [(SECOND, 3493)]*3:
        x |= bits << width
        width += size
    width += 130
    data = scans(x | STEM << (width-130), width, PREPARE+28)
    data |= RAW << width | _records(0) << (width+277) | _adapter() << (width+277+OFFSET)
    return Row(f"{data:0{len(row.data)+SPAN}b}", row.start, row.left)


def compile_row(row, levels):
    if levels < 0:
        raise ValueError("negative depth")
    for _ in range(levels):
        row = extend(row)
    return row


def exact(size, i, j, levels):
    """An entire square of independent inputs has the same bias and schedule."""
    head, bias = first(size, i, j)
    return compile_row(head, levels), bias


@lru_cache(maxsize=4)
def compact(b, levels):
    """Represent (i,j) = (1,1+b) with common bias 786."""
    return compile_row(initial(0, b, 1, 0, 31), levels)


def cell(levels, r, time, ray):
    if not 0 <= r <= levels or min(time, ray) < 0:
        raise ValueError("invalid sample")
    t = time + PREPARE*(levels-r)
    return t, t + SPAN*(levels-r) + 407 - ray


def debit_at(bias, levels, r):
    return cell(levels, r, 808+15*(bias+GAIN*r), 1119)


def guard_at(bias, levels, r):
    t, z = debit_at(bias, levels, r)
    return t+16, z+15


class Visit(NamedTuple):
    rear_positive: int
    funded_front: int
    marker: int
    debit: int
    changed_zero: int | None


def observe(row, bias, levels, bound, *, backend="auto"):
    """The funded front is i+max(r-j,0). Stop at the first refused debit."""
    if min(bias, levels, bound) < 0:
        raise ValueError("negative bound")
    queries = []
    for r in range(levels+1):
        t = 808 + 15*(bias+(GAIN-1)*r)
        probes = [cell(levels, r, 0, 128), debit_at(bias, levels, r), guard_at(bias, levels, r)]
        for a in range(bound+r+2):
            probes.extend([cell(levels, r, t+15*a, 1119), cell(levels, r, t+15*a+5, 1118)])
        queries.extend(probes)
    requests = sorted(set(queries))
    engine, data = sample(row, [(t, x, 1) for t, x in requests], backend)
    bits = {p: int(v) for p, v in zip(requests, data)}
    out = []
    for r in range(levels+1):
        t = 808 + 15*(bias+(GAIN-1)*r)
        a = next((a for a in range(bound+r+2) if not bits[cell(levels, r, t+15*a, 1119)]), None)
        if a is None:
            raise ValueError("front exceeds the sample budget")
        marker = bits[cell(levels, r, t+15*a+5, 1118)]
        positive = bits[cell(levels, r, 0, 128)]
        debit = bits[debit_at(bias, levels, r)]
        guard = bits[guard_at(bias, levels, r)] if debit else None
        out.append(Visit(positive, a+positive-1, marker, debit, guard))
        if not debit:
            break
    return engine, tuple(out)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("levels", type=int)
    args = parser.parse_args()
    print(observe(compact(args.b, args.levels), 786, args.levels, 1))


if __name__ == "__main__":
    main()
