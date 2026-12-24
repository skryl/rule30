"""Signed debit with a preserved rear at the modified front cut.

Two extra return records give a long enough rear marker. Every actual
command, count and marker sample uses forward Rule 30. The rear diagnostic
runs inverse sweeps over a single physical sample of the arithmetic cut.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated import TICKS, WIDTH
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import (
    PHASE, RAW, command, prefix,
)
from research.bobbin.relay.bobbin_relay_rail_twin_joint import trits
from research.bobbin.relay.bobbin_relay_rail_twin_race import PLUS
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE, _prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SPEED = 713
TRAILERS = ("210222102", "221200212")
DISTANCE = (208, 259)


@lru_cache(maxsize=1)
def _speed():
    return _prepare(PHASE, PLUS, SPEED)


def launch(a, b, k, m, depth, codes=(), tail="00"):
    """Add two fixed return records, then a live sign and one speed change."""
    if min(k, m, depth) < 0 or depth > (22+b)*k + 10 + 30*m:
        raise ValueError("invalid repetition count or phase")
    data, n = prefix(a, b, k, m+2, depth+60)
    cut = n+407
    data |= RAW << (n+130) | _speed() << cut
    for r, code in enumerate(codes):
        data |= command(code) << (cut+SPEED+WIDTH*r)
    west = SPEED + WIDTH*len(codes)
    return Row(f"{data:0{cut+west}b}", 1-west, f"{command(tail):0{WIDTH}b}"[::-1])


def pair(b, codes=(), tail="00"):
    """Front 599, rear b. Displacement 598 leaves a front of one."""
    return launch(0, b, 1, 0, 32, codes, tail)


def exact(size, i, j, codes=(), tail="00"):
    if not (0 <= i <= size and 0 <= j <= size):
        raise ValueError("indices outside square")
    row = launch(0, 1, 50*(i+j), 41*(2*size-i-j),
                 2460*size + 10 - 80*i - 81*j, codes, tail)
    return row, 15498*size + 445


def trigger(bias):
    if bias < 0:
        raise ValueError("expected a nonnegative displacement")
    t = 808+15*bias
    return t, t-712


def rear_date(budget, r):
    """The later ordinary sample at tick t reads site t−712."""
    if budget < 1120 or r < 0:
        raise ValueError("expected a full width budget and a nonnegative index")
    t = (1 << (budget + 15*r)) - (181 if r == 0 else 232 + 15*r)
    return t, t-712


class Reading(NamedTuple):
    before: tuple[int, int]
    debit: int
    after: tuple[int, int] | None
    rear: int | None
    next_front: tuple[int, int] | None


def observe(row, bias, bound, *, backend="auto"):
    """Measure the updated front and the rear at its own physical cut.

    The optional continuation here is one always-legal 00 instruction.
    Stop after the debit on an illegal input.
    """
    if min(bias, bound) < 0:
        raise ValueError("expected nonnegative diagnostic bounds")
    if len(row.left) != WIDTH or row.start != 1-SPEED or row.left != f"{command('00'):0{WIDTH}b}"[::-1]:
        raise ValueError("this diagnostic expects an immediate 00 continuation")
    cut = row.start + len(row.data)-1 + SPEED
    if cut <= 1120:
        raise ValueError("missing input")
    t0 = 823 + 15*bias
    frame = t0, t0-712, cut
    debit = (*trigger(bias), 1)
    points = ((t0-510, 0), (t0, SPEED), (t0+TICKS, SPEED+WIDTH))

    def bit(j, r, marker=0):
        t, offset = points[j]
        t += 15*r + 5*marker
        return t, t-offset+1+marker, 1

    queries = sorted([frame, debit] + [bit(j, r, marker) for j in range(3)
                                     for r in range(bound+1) for marker in (0, 1)])
    engine, data = sample(row, queries, backend)
    cells = dict(zip(queries, data))

    def front(j):
        for r in range(bound+1):
            if cells[bit(j, r)] == "0":
                return r, int(cells[bit(j, r, 1)])
        raise ValueError("increase the front bound")

    if cells[debit] == "0":
        return engine, Reading(front(0), 0, None, None, None)
    offset = 15*(53+bias)
    length = offset+DISTANCE[1]+15*bound+len(TRAILERS[1])
    trace = trits(int(cells[frame], 2), cut, length)
    for r in range(bound+1):
        pos = offset+DISTANCE[int(r > 0)]+15*r
        if trace[pos] == "2":
            if trace[:pos] != (PULSE*(pos//15+1))[:pos]:
                raise ValueError("unexpected rear prefix")
            if not trace.startswith(TRAILERS[int(r > 0)], pos):
                raise ValueError("missing rear terminal")
            return engine, Reading(front(0), 1, front(1), r, front(2))
    raise ValueError("increase the rear bound")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    args = parser.parse_args()
    print(observe(pair(args.b), 598, 3))


if __name__ == "__main__":
    main()
