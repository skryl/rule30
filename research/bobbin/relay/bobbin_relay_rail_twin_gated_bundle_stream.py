"""Rear-controlled subtraction followed by independent Twin instructions.

All cell samples are taken on one unedited Rule 30 orbit. Front counts
and contacts are direct. The rear measurement uses an inverse diagnostic
on the observed row at tick 28 to avoid the exponential sample dates.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_growth import MARK
from research.bobbin.relay.bobbin_relay_rail_twin import OPS, WIDTH, records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle import trigger
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_reread import OFFSET, _records
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import PHASE, RAW, prefix
from research.bobbin.relay.bobbin_relay_rail_twin_joint import boundary, trits
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SELECTOR = 0x6161AED09ADA5807789EAECF24D845C7830A2F2234DFD2CB0C80F5B882C02930E844824C409ADA5807789EAECF24D845C7830A2F2234DB47BB3CA03D5D9E5EEDF70EFE161AED09ADA5807789EAECF24D845C7830A2F2234DFD2CB0C80F5B882C02930E844824C409A9944CF949EA0622F8545C74224126204D7F4B00EF13D5C3E527ABB3C80F5D4DE0C2930E844824C51A6FE9601DE27ABB3C9361171E0C28BC88D37F4B2C3203D6E20B00A4B8F0615261DFC2A2E3FE53B4B11A6DA3DD9E407AEA6F0614971A81BFA633BF1FEB87CBDDBEE1DF
SIZE = 1687
START = OFFSET + SIZE


@lru_cache(maxsize=1)
def _selector():
    return _prepare(PHASE, SELECTOR, SIZE)


@lru_cache(maxsize=5)
def instruction(op):
    return _prepare(PHASE, records()[OPS.index(op)], WIDTH)


def launch(a, b, k, m, depth, orders=(), tail="."):
    """Encode once, followed by periodic repetitions of one command."""
    if min(k, m, depth) < 0 or depth > (22+b)*k + 10 + 30*m:
        raise ValueError("invalid repetition count or phase")
    data, n = prefix(a, b, k, m+3, depth+90)
    cut = n+407
    data |= RAW << (n+130) | _records(1) << cut | _selector() << (cut+OFFSET)
    for h, op in enumerate(orders):
        data |= instruction(op) << (cut+START+WIDTH*h)
    width = START+WIDTH*len(orders)
    return Row(f"{data:0{cut+width}b}", 1-width, f"{instruction(tail):0{WIDTH}b}"[::-1])


def pair(b, orders=(), tail="."):
    """Same first count of one, same instructions, second count b."""
    return launch(0, b, 1, 0, 32, orders, tail)


def exact(size, i, j, orders=(), tail="."):
    if not (0 <= i <= size and 0 <= j <= size):
        raise ValueError("indices outside square")
    row = launch(0, 1, 50*(i+j), 41*(2*size-i-j),
                 2460*size + 10 - 80*i - 81*j, orders, tail)
    return row, 15498*size + 634


def front_at(bias, k, r):
    if min(bias, k, r) < 0:
        raise ValueError("negative coordinate")
    t = 2098 + 15*bias + 1770*k + 15*r
    return t, t-2594-WIDTH*k


def rear_at(budget, k, r):
    if budget < 3002 or min(k, r) < 0:
        raise ValueError("invalid budget or coordinate")
    t = (1 << (budget+WIDTH*k)) - 498 - 315*k - 15*r
    return t, t-2594-WIDTH*k


class Reading(NamedTuple):
    debit: int
    changed_zero: int | None
    states: tuple[tuple[int, int], ...]


def observe(row, bias, bound, count, *, backend="auto"):
    """Recover both values for every legal prefix, without decoding the program."""
    if min(bias, bound, count) < 0 or row.right != "0":
        raise ValueError("expected nonnegative bounds and an empty eastern tail")
    width = row.start + len(row.data) - 1 + START
    if width < 3002:
        raise ValueError("missing finite input patch")
    debit = (*trigger(bias), 1)
    zero = 824+15*bias, 111+15*bias, 1
    frame = (28, 28-2594-WIDTH*count, width+WIDTH*count)
    front = [[(*front_at(bias, k, r), 1) for r in range(bound+k+1)]
             for k in range(count+1)]
    queries = sorted([frame, zero, debit] + [p for strip in front for p in strip])
    engine, data = sample(row, queries, backend)
    cells = dict(zip(queries, data))
    if cells[debit] == "0":
        return engine, Reading(0, None, ())
    image = int(cells[frame], 2)
    out = []
    for k, strip in enumerate(front):
        a = next((r for r, p in enumerate(strip) if cells[p] == "0"), None)
        if a is None:
            raise ValueError("missing front marker in legal range")
        depth = 35 + 21*k
        trace = trits(image, width+WIDTH*k, 15*(depth+bound+k) + len(MARK))
        b = boundary(trace, PULSE, MARK) - depth
        if not 0 <= b <= bound+k:
            raise ValueError("missing rear marker in legal range")
        out.append((a, b))
    return engine, Reading(1, int(cells[zero]), tuple(out))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("orders", nargs="*")
    args = parser.parse_args()
    print(observe(pair(args.b, args.orders), 787, 1, len(args.orders)))


if __name__ == "__main__":
    main()
