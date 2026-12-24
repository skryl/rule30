"""Quotient and a one-hot remainder from repeated Rule 30 zero tests.

The compiler uses a divisor-specific bridge and inverse phase. It never
computes the quotient, remainder or a branch. The readout samples only
forward cells. The depth is fixed before launch.
"""

from argparse import ArgumentParser
from functools import lru_cache
import subprocess
from typing import NamedTuple

from research import REPO_ROOT
from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_twin import WIDTH, records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain import SPAN, PREPARE
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import (
    _adapter, exact as first, launch as initial,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_reread import OFFSET, _records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import SELECTOR, SIZE
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import RAW, STEM
from research.bobbin.relay.bobbin_relay_rail_twin_stage import SECOND
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def preset(divisor):
    if divisor < 1:
        raise ValueError("expected a positive divisor")
    return divisor-1


def lag(d):
    return PREPARE+165*d


def span(d):
    return SPAN+SIZE*d


def inverse(data, width, ticks, backend="auto"):
    """The moving ray window has a zero eastern boundary at every step."""
    exe = REPO_ROOT / "preload_fast"
    if backend == "python" or (backend == "auto" and not exe.is_file()):
        return scans(data, width, ticks)
    p = subprocess.run([exe, backend], check=True, text=True, capture_output=True,
                       input=f"{ticks} 0 {data:0{width}b}\n")
    _, bits = p.stdout.splitlines()
    if len(bits) != width:
        raise ValueError("wrong inverse patch size")
    return int(bits, 2)


def extend(row, divisor, *, backend="auto"):
    d = preset(divisor)
    x = int(row.data, 2)
    width = len(row.data)
    mask = (1 << width) - 1
    for _ in range(28):
        x = (x ^ (x << 1 | x << 2)) & mask
    for bits, size in [(SELECTOR, SIZE)]*(4+d) + [(records()[2], WIDTH)] + [(SECOND, 3493)]*3:
        x |= bits << width
        width += size
    data = inverse(x | STEM << width, width+130, lag(d)+28, backend)
    data |= RAW << (width+130) | _records(0) << (width+407) | _adapter() << (width+407+OFFSET)
    return Row(f"{data:0{len(row.data)+span(d)}b}", row.start, row.left)


def prepare(row, divisor, bound):
    d = preset(divisor)
    if bound < 0:
        raise ValueError("negative bound")
    for _ in range(bound+d):
        row = extend(row, divisor)
    return row


def exact(accumulator, dividend, divisor, bound):
    d = preset(divisor)
    if not 0 <= dividend <= bound or not 0 <= accumulator <= bound:
        raise ValueError("expected inputs inside the square")
    row, bias = first(bound+d, accumulator, bound-dividend+d)
    return prepare(row, divisor, bound), bias


@lru_cache(maxsize=2)
def compact(a):
    """Division by two of one or two. The front starts at zero."""
    if a not in (1, 2):
        raise ValueError("expected one or two")
    return prepare(initial(0, 2-a, 1, 0, 31), 2, 2)


def diagonal(a, divisor, bound):
    """Compact (accumulator, dividend) = (a,a) when bound+d fits in 32."""
    d = preset(divisor)
    if not 0 <= a <= bound or bound+d > 32:
        raise ValueError("compact interval exceeded")
    return prepare(initial(0, 0, 1, 0, 32-(bound-a+d)), divisor, bound), 788-(bound+d)


def pin(divisor, r):
    d = preset(divisor)
    if not 0 <= r <= d:
        raise ValueError("invalid residue")
    t = 1+lag(d)*r
    return t, t+span(d)*r+277


def front_at(bias, divisor, bound, r):
    d = preset(divisor)
    if min(bias, bound, r) < 0:
        raise ValueError("invalid front coordinate")
    t = 28+15*(bias+(1171+87*d)*bound+r)+lag(d)*d
    return t, t+span(d)*d+408


class Output(NamedTuple):
    total: int
    pins: tuple[int, ...]


def observe(row, bias, divisor, bound, *, backend="auto"):
    """Measure the unary result and every raw residue contact."""
    if min(bias, bound) < 0:
        raise ValueError("negative bound")
    controls = [pin(divisor, r) for r in range(divisor)]
    front = [front_at(bias, divisor, bound, r) for r in range(2*bound+1)]
    requests = sorted(controls+front)
    engine, vals = sample(row, [(t, p, 1) for t, p in requests], backend)
    bits = dict(zip(requests, vals))
    answer = next((r for r, site in enumerate(front) if bits[site] == "0"), None)
    if answer is None:
        raise ValueError("missing output marker")
    return engine, Output(answer, tuple(int(bits[site]) for site in controls))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=int, choices=(1, 2))
    args = parser.parse_args()
    print(observe(compact(args.input), 787, 2, 2))


if __name__ == "__main__":
    main()
