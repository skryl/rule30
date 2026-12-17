"""Test a physical NOR of two independently regenerated Queue contacts."""
from argparse import ArgumentParser
from itertools import product

from research.compass_queue.flare_retry_duet.compass_queue_flare_retry_duet import LEFT, MARKER
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.dyad.watch_head_canal_dyad import digits, fuel, turns, walk

PAD = 153
SITE, STAMP, TICK = 1119, digits(359222509, 30), 12279
SECOND = digits(710864456, 30)
END = 12749


def install(a, b):
    z = MARKER | PAD << 32 | fuel(a, b) << 42
    return Row(digits(z, 102), 0, LEFT)


def taps(a, b):
    z = fuel(a, b)
    _, (e, _), (f, _) = turns(str(a)+str(b), 2)
    east = 42+(walk(z, 2 << 5)^z).bit_length()-1
    west = 42+(walk(z, 2 << 7)^z).bit_length()-1
    return e, f, e+east, f+east, f+west


def edits(a, b, u, v, w):
    if any(k not in (0, 1) for k in (u, v, w)):
        raise ValueError("expected three switch bits")
    e, f, first, right, left = taps(a, b)
    return ((e, first),)*u + ((f, left),)*w + ((f, right),)*v


def expected(a, b, u, v, w):
    aa = (1-a) ^ u ^ v
    bb = ((1-b) & (1-(a & u))) ^ w
    return aa, bb, 1-(aa | bb)


def cases():
    return product((0, 1), repeat=5)


def replay(a, b, u=0, v=0, w=0, backend="auto"):
    """Find every occurrence of either stationary stamp up to plate passage."""
    cuts = edits(a, b, u, v, w)
    e, f, first, right, left = taps(a, b)
    if not e < f < TICK or not SITE+30 < left < right:
        raise AssertionError("wrong tap order")
    row = install(a, b)
    # The orbit runner samples before applying a same-tick flip.
    probes = [(0, 92, 1), (0, 95, 1), (e, first, 1), (f, left, 1), (f, right, 1)]
    requests = sorted([(t, SITE-1, 32) for t in range(END+1)]+probes)
    engine, rows = sample(row, requests, backend, flips=cuts)
    bits, seen, next_seen = [], [], []
    for (t, _, n), word in zip(requests, rows, strict=True):
        if n == 1:
            bits.append(int(word))
        elif n == 32:
            if word[1:31] == STAMP:
                seen.append((t, int(word[31])))
            if word[:30] == SECOND:
                next_seen.append((t, int(word[30])))
    if bits[:3] != [b, a, 1-a]:
        raise AssertionError(("wrong input or first mark", bits))
    aa, bb = bits[4] ^ v, bits[3] ^ w
    value = 1-(aa | bb)
    if seen != [(TICK, value)] or next_seen != [(TICK+1, 1-value)]:
        raise AssertionError(("wrong stamped reports", seen, next_seen))
    return engine, (aa, bb, value)


def check_tail():
    if any(prefix in LEFT[::-1]*2 for prefix in (STAMP, SECOND)):
        raise AssertionError("stamp on the periodic plate")
    if not all(t//11 > SITE+29+t % 11 for t in range(END, END+11)):
        raise AssertionError("plate has not covered the first stamp")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("auto", "scalar", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run make orbit_fast")
    check_tail()
    for job in cases():
        engine, values = replay(*job, backend=args.backend)
        if values != expected(*job):
            raise AssertionError((job, values))
        print(engine, "input", *job[:2], "cuts", *job[2:],
              "contacts", *values[:2], "output", values[2])


if __name__ == "__main__":
    main()
