"""A two-ended input controls a signed counter using one shared western wire.

All inverse scans are finite initial preparation or optional measurement.
The two pin readings, count readbacks and debit test come from the forward
Rule 30 orbit. None of the sampled bits is inserted back into the row.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_twin_gated import TICKS, WIDTH, record
from research.bobbin.relay.bobbin_relay_rail_twin_joint import boundary, trits
from research.bobbin.relay.bobbin_relay_rail_twin_stage import (
    BEFORE, END, H, HEAD, LEAD, PULSE, _decode, _prepare, program,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

STEM = 0x570F9407A8188BE1525C760
EARLY = 0xBFA5961901EB7105805261D830A930E844824C409A9944CF97BB7DC3BF8545C7FCA7696234DB47BB3C80F5D4DE0C2A
PLATE = _prepare("0", EARLY, 376)
PHASE = PULSE + PULSE[:9]


@lru_cache(maxsize=4)
def command(code):
    return _prepare(PHASE, record(code, prepared=False), WIDTH)


@lru_cache(maxsize=16)
def prefix(a, b, k, m, depth):
    """The reference row has k first records, the turn, m second records and the stem."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    if min(k, m, depth) < 0 or depth > (22 + b)*k + 10 + 30*m:
        raise ValueError("invalid repetition count or inverse phase")
    raw, width = program(k, m)
    n = H + width
    head = HEAD ^ (a << 28) ^ (b << 11)
    block = _prepare(BEFORE, raw | STEM << width, width + 91)
    x = head | block << H
    for _ in range(13):
        x ^= (x << 1) | (x << 2)
    return scans(x, n + 91, 15*depth + 24), n


def launch(a, b, k, m, depth, codes=(), tail="11"):
    """Sites 1 through 376 always carry the same plate. Site 0 begins the commands."""
    data, n = prefix(a, b, k, m, depth)
    data |= PLATE << (n + 91)
    for r, code in enumerate(codes):
        data |= command(code) << (n + 467 + WIDTH*r)
    size = n + 467 + WIDTH*len(codes)
    return Row(f"{data:0{size}b}", 1 - WIDTH*len(codes), f"{command(tail):0{WIDTH}b}"[::-1])


def pair(a, b, k, codes=(), tail="11"):
    return launch(a, b, k, 0, 22*k + 10, codes, tail)


def grid(size, i, j, codes=(), tail="11"):
    if not (0 <= i <= size and 0 <= j <= size):
        raise ValueError("expected both indices inside the square")
    return launch(1, 0, 15*i + 40*(size-j), 11*(size-i) + 33*j,
                  1210*size + 10, codes, tail)


def alarm(r):
    if r < 0:
        raise ValueError("expected a nonnegative visit index")
    return 1704 + TICKS*r, -253 - 593*r


def monitor(row, length, *, backend="auto"):
    """A single predetermined cell per visit. Ignore samples after the first low."""
    if length < 1:
        raise ValueError("expected a positive number of tests")
    engine, result = sample(row, [(*alarm(r), 1) for r in range(length)], backend)
    return engine, "".join(result)


class Reading(NamedTuple):
    front: int
    old_marker: int
    rear: int
    pin: int
    contacts: str
    visits: tuple[tuple[int, int], ...]


def observe(row, length, bound, *, backend="auto"):
    """Measure both train ends and read the counter after each transfer.

    The caller supplies a generous bound on both incoming counts for this
    optional diagnostic. The alarm never uses such a bound. Contacts are
    reported at sites 377 and 376 in that order.
    """
    if length < 1 or bound < 0:
        raise ValueError("invalid diagnostic range")

    def read(r, k, b):
        tick = 354 + TICKS*r + 15*k + 5*b
        return tick, tick - WIDTH*r + 1 + b, 1

    n = row.start + len(row.data) - 468
    if n < 2:
        raise ValueError("missing input")
    frame = (24, 492, n)
    ahead = [(t, t+468, 2) for t in range(24, 24 + 15*bound + 9)]
    pins = [(0, 377, 1), (1, 376, 2)]
    queries = sorted([frame] + pins + ahead +
                     [read(r, k, b) for r in range(length)
                      for k in range(bound+r+1) for b in (0, 1)] +
                     [(*alarm(r), 1) for r in range(length)])
    engine, bits = sample(row, queries, backend)
    cells = dict(zip(queries, bits))
    trace = "".join("2" if cells[w][0] == "1" else cells[w][1] for w in ahead)
    i, a = _decode(trace, PULSE[::-1], LEAD)
    j = boundary(trits(int(cells[frame], 2), n, 15*bound+len(END)), PULSE, END)
    visits = []
    for r in range(length):
        for k in range(bound + r + 1):
            if cells[read(r, k, 0)] == "0":
                visits.append((k, int(cells[read(r, k, 1)])))
                break
        else:
            raise ValueError("missing pulse terminator")
        if cells[(*alarm(r), 1)] == "0":
            break
    return engine, Reading(i, a, j, int(cells[pins[0]]), cells[pins[1]][::-1], tuple(visits))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--a", type=int, default=0, choices=(0, 1))
    parser.add_argument("--mode", choices=("direction", "retain", "spend"), default="direction")
    parser.add_argument("--visits", type=int, default=4)
    parser.add_argument("--tests", type=int)
    args = parser.parse_args()
    codes = () if args.mode == "direction" else ("10",)
    tail = "00" if args.mode == "retain" else "11"
    row = pair(args.a, args.b, args.k, codes, tail)
    engine, data = observe(row, args.visits, 154*args.k+67)
    print(engine, data)
    if args.tests is not None:
        engine, probes = monitor(row, args.tests)
        idx = probes.find("0")
        print(engine, f"high for {args.tests} tests" if idx < 0 else
              f"first low at visit {idx}, tick and site {alarm(idx)}")


if __name__ == "__main__":
    main()
