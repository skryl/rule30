"""Single-site comparisons on small rays from CouplerDartResult.

Each run below is an ordinary forward orbit.  The rays have the same
eastern header as the source family, with small rank and shortened setup.
"""
from argparse import ArgumentParser
from itertools import product

from research.copper.dart.copper_dart import advance, install, ranks
from research.general.orbits.orbits import sample
from research.queue_veto.contact.queue_veto_contact import LOCKS
from research.watch_head_canal.overview.watch_head_canal import PACKET

PAIRS = tuple(product((0, 1), repeat=2))


def sites(gap, remaining):
    """Number of changed cells at the lower operand, including the pin."""
    if gap < 1 or remaining < 0:
        raise ValueError("expected a positive gap and a nonnegative time")
    return 1 if remaining % 2 == 0 else (2 if gap % 2 else 3)


def replay(gap, tail="", setup=2, backend="auto"):
    """Require exact quiet or first canonical report, and test both pin pairs."""
    seen = {}
    for a, b in PAIRS:
        row, low, high, d, travel = install(gap, a, b, tail, setup)
        collision = setup+travel
        wire = collision+(9 if gap == 1 else 2)
        latency, lock = (87, 57) if gap == 1 else (74, 44)
        due = collision+latency+129*(d//41)
        receiver = [(t, 0, 17) for t in range(due+2)]
        # All possible differences lie inside this finite expanding cone.
        begin = row.start-collision
        width = len(row.data)+2*collision
        strips = [(setup+t, begin, width) for t in range(travel+1)]
        probes = [(wire, d+29, 1), (collision+lock, d+1, 11)]
        windows = sorted(receiver+strips+probes)
        mode, rows = sample(row, windows, backend)
        out = dict(zip(windows, rows))
        seen[a, b] = [int(out[p][::-1], 2) for p in strips]
        if out[probes[0]] != str(1-a*b):
            raise AssertionError(("wrong NAND", a, b))
        seq = [out[key] for key in receiver]
        hit = next((i for i, bits in enumerate(seq) if bits.startswith("01")), None)
        fail = next((i for i in range(13, len(seq)) if seq[i][0] != seq[i-13][0]), None)
        if a and b:
            if hit is not None or fail is not None:
                raise AssertionError("quiet run reported")
            if int(out[probes[1]][::-1], 2) not in LOCKS[(2+lock) % 13]:
                raise AssertionError("quiet run missed its lock")
        elif (hit, fail) != (due, due+1) or int(seq[due][::-1], 2) != PACKET << 1:
            raise AssertionError(("wrong report", a, b, hit, fail))
    for bit in (0, 1):
        if seen[0, bit][0] ^ seen[1, bit][0] != 1 << (high-begin):
            raise AssertionError("enable changes more than its own cell")
        for t in range(travel+1):
            size = sites(gap, travel-t)
            wanted = ((1 << size)-1) << (low+t+1-size-begin)
            if seen[bit, 0][t] ^ seen[bit, 1][t] != wanted:
                raise AssertionError(("wrong lower strip", gap, bit, t, size))
    for y00, y01, y10, y11 in zip(*(seen[p] for p in PAIRS)):
        depend_a = (y00 ^ y10) | (y01 ^ y11)
        depend_b = (y00 ^ y01) | (y10 ^ y11)
        if depend_a & depend_b:
            raise AssertionError("joint dependence before contact")
    return mode, collision, wire, due


def geometry(k, setup=2, native=None):
    """Measure the actual first two ranks on each of four installed rows."""
    _, gaps, tail = ranks(k, native)
    g = gaps[1]
    words = []
    for a, b in PAIRS:
        row, lo, hi, _, _ = install(g, a, b, tail, setup)
        start = hi+len(tail)-setup-127
        words.append(sum(row[start+j] << j for j in range(128)))
    period = 128 << (k+1)
    once = advance(words, period, native)
    twice = advance(once, period, native)
    measured = []
    for (a, b), x, y, z in zip(PAIRS, words, once, twice):
        r = (x ^ y).bit_length()-1
        s = (x ^ z).bit_length()-1
        if r != hi-setup-start or s < 0:
            raise AssertionError("wrong enable cell or missing second tap")
        if (a or gaps[0] == g) and s != lo-setup-start:
            raise AssertionError("wrong second tap when required")
        measured.append(r-s)
    return gaps, tuple(measured), tail


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    cli.add_argument("--rank", type=int, default=9)
    args = cli.parse_args()
    pair, measured, suffix = geometry(args.rank, native=args.native)
    print("cleared gaps", pair, "installed gaps", measured)
    print("backend, contact, wire, report", replay(pair[1], suffix))
