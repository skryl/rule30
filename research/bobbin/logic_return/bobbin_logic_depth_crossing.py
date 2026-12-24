"""Recognize a return at a ray crossing and replay the adjacent answer."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.bobbin.logic_return.bobbin_logic_depth_carry import locate, seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

HEADER = "1100000001000"


@dataclass(frozen=True)
class Detection:
    start: int
    contact: int
    depth: int
    next_depth: int
    inputs: tuple
    changed: int
    next_answer: int


def crossing(bit, start, later, horizon):
    """The detector sees physical sites, moving one step per tick.

    Each launch scan needs one flag saying whether both cells have
    remained high. The number of simultaneous scans is unrestricted.
    The horizon only limits the recorded test data.
    """
    def pair(q, v):
        site = q-v-26
        return bit(q+v, site), bit(q+v, site+1)

    def first(q):
        for v in range(horizon+1):
            west, east = pair(q, v)
            if not (west and east):
                return v, 2 if east else 1
        raise ValueError("increase recording horizon for first fall")

    lag, shift = first(start)
    first_site = start-lag-24-shift
    written = start+lag+1

    def line(r):
        return first_site-1+(r-written)

    for q in later:
        for v in range(horizon+1):
            west, east = pair(q, v)
            r = q+v
            if q-v-26 == line(r)+shift:
                if not east or (shift == 2 and not west):
                    break
                # All earlier pairs were high. The adjacent four cells
                # two ticks ago determine the operation on the fourth.
                u, x, y, z = (bit(r-2, line(r-2)+j) for j in (1, 0, -1, -2))
                changed = z ^ bit(r, line(r)-2)
                neighbor = bit(r+shift, line(r+shift)-1)
                if changed != (u & (x == y)) or changed != (u & (1 ^ neighbor)):
                    raise AssertionError(("gate", r, u, x, y, z, changed, neighbor))

                # Decode independently after the report to test its meaning.
                depth = start+lag-26-first_site
                wait, side = first(q)
                new_depth = 2*wait-2+side
                answer = bit(q+wait+1, q-wait-24-side-1)
                if (new_depth <= depth or u != (new_depth == depth+1) or
                        (u and (wait+1 != lag+shift or answer != neighbor or answer != x ^ y))):
                    raise AssertionError(("next write", r, depth, new_depth, answer))
                return Detection(start, r, depth, new_depth, (u, x, y, z), changed, answer)
            if not (west and east):
                break
    raise ValueError("no crossing in recorded data")


def replay(rank, bits=(0, 0, 0, 0), visit=0, *, horizon=32, full=False, backend="auto"):
    """The rank, visit and schedule choose the recording, never the crossing."""
    if len(bits) != 4 or any(x not in (0, 1) for x in bits):
        raise ValueError("expected four data bits")
    if min(rank, visit, horizon) < 0:
        raise ValueError("negative argument")
    place = locate(0, 0, rank)
    p, d = place.period, place.depth
    data = "".join(map(str, reversed(bits)))+"0"*d+seed(0, 0)
    row = Row(data, -26-d-4)
    start = p*(2*visit+1)
    # Record one extra launch beyond the expected answer.
    end = start+p+8192
    if full:
        times = range(start, end+1)
        _, headers = sample(row, ((r, r-26, 13) for r in times), backend)
        hits = [r for r, raw in zip(times, headers, strict=True) if raw == HEADER]
        if hits != list(range(start, end+1, 8192)):
            raise AssertionError("clock")
    else:
        hits = list(range(start, end+1, 8192))
    width = 2*horizon+10
    ticks = sorted({s+j for s in hits for j in range(horizon+3)})
    engine, words = sample(row, ((r, r-26-width, width+13) for r in ticks), backend)
    records = dict(zip(ticks, words, strict=True))
    if any(records[q][width:] != HEADER for q in hits):
        raise AssertionError("missing header")

    def bit(r, site):
        i = site-(r-26-width)
        if r not in records or not 0 <= i < width+13:
            raise ValueError("test recording does not contain this cell")
        return int(records[r][i])

    result = crossing(bit, hits[0], hits[1:], horizon)
    if result.depth != d or result.contact != start+p+(d+1)//2:
        raise AssertionError(("first crossing", rank, result))
    return engine, result


def table(rank, visit=0, *, backend="auto"):
    cases = []
    for bits in product((0, 1), repeat=4):
        engine, result = replay(rank, bits, visit, backend=backend)
        cases.append(result)
    if len({r.inputs for r in cases}) != 16 or sum(r.changed for r in cases) != 4:
        raise AssertionError("incomplete input table or wrong number of toggles")
    return engine, tuple(cases)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--ranks", type=int, default=5)
    args = parser.parse_args()
    for rank in range(args.ranks):
        engine, cases = table(rank)
        print(engine, rank, len(cases), "rows", sum(r.changed for r in cases), "toggles", cases[0])
    print("all headers", replay(2, full=True))
