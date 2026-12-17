"""Replay two independent edits, followed by any even number of visits."""
import argparse

from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.general.ruler.ruler import PERIOD, SEED, TRIT, taps
from research.general.counted.wire import B

WAIT = (2, 2, 7, 3, 7, 4, 8, 5, 7, 12, 8, 8, 12, 14, 15, 10, 14, 11, 13, 12)


def gate(r, q, b, c):
    a = q ^ ((0x997e3 >> r) & 1)
    d = b ^ ((0x725c5 >> r) & 1)
    out = c ^ ((0x40198 >> r) & 1) ^ (a & d)
    enable = b ^ ((0x20080 >> r) & 1) ^ (q & ((0x10 >> r) & 1))
    return out, enable


def verify():
    for r in range(20):
        assert 2+2*WAIT[r] <= 18+r
        for c in range(2):
            mixed = 0
            for q in range(2):
                for b in range(2):
                    w = str(c)+str(b)+B[20-r:]+TRIT[1 if q else 2]
                    y = evolve(packed(w), WAIT[r])
                    out = gate(r, q, b, c)
                    assert out == (y & 1, (y >> 1) & 1)
                    mixed ^= out[0]
            assert mixed == 1


def ordinary(i, visits, backend="auto"):
    """The same seed for every i, digit, target, and visit."""
    d, following = taps(i+2)[-2:]
    n, r = divmod(d, 20)
    j, period = -1-d, PERIOD << i
    windows = []
    for m in range(visits):
        t = period*m+12*n
        s = t+WAIT[r]
        windows.extend([(t, t+j-1, 18+r), (s, s+j-2, 3), (s+1, s+j-1, 1)])
    _, raw = sample(SEED, windows, backend)
    targets = []
    for m in range(visits):
        t = period*m+12*n
        s = t+WAIT[r]
        incoming, output, third = raw[3*m:3*m+3]
        assert incoming[2:] == B[20-r:]+TRIT[1]
        c, b = map(int, incoming[:2])
        old, written, control = map(int, output)
        assert b == (int(B[19-r]) ^ (m & 1))
        assert (written, control) == gate(r, 1, b, c)
        assert int(third) == (old ^ (written | control))
        if m >= 2:
            assert c == (targets[m-2] ^ (following == d+1))
        targets.append(c)
        yield s, b, c, written, control, old, int(third)


def compare(i, visits, m=0, backend="auto"):
    """Make the four diagnostic copies at one actual gate output.

    The copied interval contains every future cone queried below.
    The two mask cells occupy offsets 1 and 2 of that interval.
    """
    d = taps(i+1)[-1]
    n, r = divmod(d, 20)
    j, period = -1-d, PERIOD << i
    tick = period*m+12*n+WAIT[r]
    length = 3+4*period*(visits-1)
    _, (word,) = sample(SEED, [(tick, tick+j-2, length)], backend)
    points = []
    for k in range(visits):
        t = 2*k*period
        points.extend([(t, t+j-2, 3), (t+1, t+j-1, 1)])
    for b in range(2):
        results = []
        for c in range(2):
            row = Row(word[0]+str(c)+str(b)+word[3:], j-2)
            _, data = sample(row, points, backend)
            results.append(list(zip(data[::2], data[1::2])))
        for k, ((a, u), (z, v)) in enumerate(zip(*results)):
            assert a[2] == z[2] == str(b)
            assert a[1] != z[1] and a[0] == z[0]
            assert (u != v) == (b == 0)
            yield tick+2*k*period, b, a, z, int(u), int(v)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digit", type=int)
    parser.add_argument("--visits", type=int, default=4)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--at", type=int, default=0, help="index of the edited gate")
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "python", "scalar", "avx2", "avx512"])
    args = parser.parse_args()
    if min(args.digit, args.at) < 0 or args.visits < 1:
        parser.error("use nonnegative indices and a positive visit count")
    verify()
    if args.compare:
        print("    tick  mask  first  second  output  output")
        for t, b, a, z, u, v in compare(args.digit, args.visits, args.at, args.backend):
            print(f"{t:8d}  {b:4d}  {a:>5}  {z:>6}  {u:6d}  {v:6d}")
    else:
        print("    tick  digit  target  write  mask  before  after")
        for t, b, c, w, a, p, v in ordinary(args.digit, args.visits, args.backend):
            print(f"{t:8d}  {b:5d}  {c:6d}  {w:5d}  {a:4d}  {p:6d}  {v:5d}")
