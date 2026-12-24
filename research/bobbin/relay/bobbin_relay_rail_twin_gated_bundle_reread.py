"""Read the changed count, feed a physical XOR and return both counts.

The two launch selectors do not change the western program. The inserted
guard sets the next marker to its immediate operand. Rear measurement uses
a backward diagnostic on the ordinary row at the return cut.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle import SPEED, trigger
from research.bobbin.relay.bobbin_relay_rail_twin_gated import WIDTH
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import (
    PHASE, RAW, command, prefix,
)
from research.bobbin.relay.bobbin_relay_rail_twin_joint import trits
from research.bobbin.relay.bobbin_relay_rail_twin_race import PLUS
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

GUARD = (
    0x6161AED09AFE96204D4CA267CA4F5767901EB87CBDDBEE1DF,
    0x6161AED09ADA5807789EAECF203D70F949EADB3CA4F503117,
)
SIZE = 195
OFFSET = SPEED + SIZE
TRAILERS = (
    ("2121002021212", "2122102221212"),
    ("2212002122120", "2122120021221"),
)


@lru_cache(maxsize=2)
def _records(c):
    return _prepare(PHASE, PLUS, SPEED) | (_prepare(PHASE, GUARD[c], SIZE) << SPEED)


def launch(a, b, k, m, depth, c):
    """Three return records, a live sign, a speed record and a guard."""
    if min(k, m, depth) < 0 or depth > (22+b)*k + 10 + 30*m:
        raise ValueError("invalid repetition count or phase")
    if c not in (0, 1):
        raise ValueError("guard must be zero or one")
    data, n = prefix(a, b, k, m+3, depth+90)
    data |= RAW << (n+130) | _records(c) << (n+407)
    return Row(f"{data:0{n+407+OFFSET}b}", 1-OFFSET, f"{command('00'):0{WIDTH}b}"[::-1])


def pair(b, c):
    return launch(0, b, 1, 0, 32, c)


def exact(size, i, j, c):
    if not (0 <= i <= size and 0 <= j <= size):
        raise ValueError("indices outside square")
    row = launch(0, 1, 50*(i+j), 41*(2*size-i-j),
                 2460*size + 10 - 80*i - 81*j, c)
    return row, 15498*size + 634


def distance(c, r):
    return 251 if r == 0 else (311 if c else 304)


def rear_date(budget, c, r):
    if budget < 1315 or c not in (0, 1) or r < 0:
        raise ValueError("invalid return budget, guard or index")
    t = (1 << (budget + 15*r)) - (distance(c, r)-27 + 15*r)
    return t, t-907


class Reading(NamedTuple):
    debit: int
    changed: int | None
    zero: str
    xor: int | None
    returned: tuple[int, int] | None
    rear: int | None


def observe(row, bias, bound, *, backend="auto"):
    """Sample both front cuts and invert just the final rear diagnostic."""
    if min(bias, bound) < 0 or row.start != 1-OFFSET:
        raise ValueError("wrong displacement, bound or layout")
    cut = len(row.data)
    t0 = 823+15*bias
    t1 = t0+135
    frame = (t1, t1-907, cut)
    debit = (*trigger(bias), 1)
    contacts = ((t0+1, t0-712, 1), (t0+2, t0-713, 2), (t0+2, t0-714, 1),
                (t0+3, t0-713, 1))

    def bit(j, r, marker=0):
        t = (t1 if j else t0) + 15*r + 5*marker
        return t, t - (907 if j else 712) + marker, 1

    queries = sorted([frame, debit, *contacts] + [bit(j, r, marker) for j in range(2)
                     for r in range(bound+1) for marker in (0, 1)])
    engine, data = sample(row, queries, backend)
    cells = dict(zip(queries, data))
    if cells[debit] == "0":
        return engine, Reading(0, None, "", None, None, None)

    def front(j):
        for r in range(bound+1):
            if cells[bit(j, r)] == "0":
                return r, int(cells[bit(j, r, 1)])
        raise ValueError("increase the front bound")

    v = [cells[p] for p in contacts]
    c = int(v[2])
    offset = 15*(62+bias)
    trace = trits(int(cells[frame], 2), cut, offset+311+15*bound+len(TRAILERS[0][0]))
    for r in range(bound+1):
        pos = offset + distance(c, r) + 15*r
        if trace[pos] == "2":
            if trace[:pos] != (PULSE*(pos//15+1))[:pos]:
                raise ValueError("unexpected rear prefix")
            if not trace.startswith(TRAILERS[int(r > 0)][c], pos):
                raise ValueError("missing rear terminal")
            return engine, Reading(1, front(0)[0], v[0]+v[1], int(v[3]), front(1), r)
    raise ValueError("increase the rear bound")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("c", type=int, choices=(0, 1))
    args = parser.parse_args()
    print(observe(pair(args.b, args.c), 787, 3))


if __name__ == "__main__":
    main()
