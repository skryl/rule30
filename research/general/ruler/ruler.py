"""Read and trigger an unbounded sequence of register sites from one defect."""
import argparse

from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve, machines, packed
from research.general.rule30.rule30 import Row
from research.general.counted.wire import B

PERIOD = 384
TRIT = machines()["trit"].states
DEFECT = B[:14]+"0"+B[15:]
SEED = Row(DEFECT, 0, B[::-1], B)
XOR = (1, 5, 2, 4, 3, 7, 5, 7, 5, 10, 7, 11, 8, 10, 9, 13, 11, 13, 11, 16)
GATE = (1, 5, 7, 4, 8, 7, 5, 10, 9, 10, 7, 11, 13, 10, 14, 13, 11, 16, 15, 16)


def verify():
    assert DEFECT[:16] == TRIT[1] and B[14] == "1"
    assert evolve(packed(B*3), 12) & ((1 << 20)-1) == packed(B)
    for d, (t, u) in enumerate(zip(XOR, GATE)):
        i = 19-d
        assert i+2+2*u <= 36 and t <= u
        x = packed(B+TRIT[1])
        y = packed(B+TRIT[2])
        assert (evolve(x, t) >> i) & 1 == 1
        assert (evolve(y, t) >> i) & 1 == 0
        assert (evolve(x, u) >> i) & 3 == 1


def taps(digits, head=DEFECT):
    """Discover the first changed cells on the full periodic background.

    Only retain as much of the left strip as needed. The B tiles on
    the right recur after twelve ticks by the 60-cell check in verify.
    """
    if digits < 0:
        raise ValueError("expected a nonnegative digit count")
    size = 1
    while True:
        initial = packed(B*size + head)
        bits = 20*size+len(head)
        mask = (1 << bits)-1
        border = packed(B*2) << bits
        x, tick, found = initial, 0, []
        for i in range(digits):
            goal = PERIOD << i
            while tick < goal:
                x = evolve(x | border, 12) & mask
                tick += 12
            difference = x ^ initial
            if not difference:
                break
            d = 20*size - difference.bit_length()
            assert 0 <= d <= (640 << i)-15
            assert not found or found[-1] < d
            found.append(d)
        if len(found) == digits:
            return found
        size *= 2


def active(k):
    if k <= 0:
        raise ValueError("launch zero has no first mismatch")
    return (k & -k).bit_length()-1


def gate(k, d):
    n, r = divmod(d, 20)
    t = PERIOD*k+12*n+GATE[r]
    return t, t-1-d


def replay(count, backend="auto"):
    """Compare the launch, scan, pulse and neighboring write on one orbit."""
    positions = taps(count.bit_length())
    windows = []
    events = []
    for k in range(1, count+1):
        last = active(k)
        n = positions[last]//20
        scan = []
        for j in range(n+1):
            t = PERIOD*k+12*j
            w = t, t-20*(j+1), 36
            windows.append(w)
            scan.append(w)
        for i, d in enumerate(positions[:last+1]):
            t, a = gate(k, d)
            windows.extend([(t, a-1, 3), (t+1, a, 1)])
            events.append((k, i, last, d, t, a, scan))
    if not windows:
        return
    windows = sorted(set(windows))
    _, result = sample(SEED, windows, backend)
    seen = dict(zip(windows, result))
    for k, i, last, d, t, a, scan in sorted(events, key=lambda x: (x[4], x[5])):
        if i == last:
            for window in scan[:-1]:
                assert seen[window] == B+TRIT[1]
            word = seen[scan[-1]]
            p = 19-d%20
            assert word[20:] == TRIT[1]
            assert word[p+1:20] == B[p+1:] and word[p] != B[p]
        y, bit, right = map(int, seen[t, a-1, 3])
        out = int(seen[t+1, a, 1])
        assert bit == int(i != last) and right == 0 and out == (bit ^ y)
        yield k, i, d, t, a, bit, y, out


def intervene(i, times=4):
    """A diagnostic edit at the first odd read, followed by no other edits."""
    from research.general.channel.channel import observe
    d = taps(i+1)[i]
    tick, a = gate(1 << i, d)
    windows = [(tick+1, a, 1)] + [
        (*gate(k << i, d), 1) for k in range(2, times+2)
    ]
    ordinary = list(observe(SEED, windows))
    edited = list(observe(SEED, windows, (tick, a)))
    for (t, j, _), b, c in zip(windows, ordinary, edited):
        assert b != c
        yield t, j, b, c



def carry(i, visits=4, backend="auto"):
    """Copy the next phase of one block. Leave its receiving bit untouched."""
    if i < 0 or visits < 1:
        raise ValueError("expected a nonnegative digit and positive visit count")
    a, b = taps(i+2)[-2:]
    period = PERIOD << i
    lo, length = -1-b, b-a+1
    points = [(n*period, n*period+lo, length) for n in range(visits+1)]
    _, standard = sample(SEED, points, backend)
    assert standard[0][-1] != standard[1][-1]
    # The first cell is the target. The remaining cells form the source.
    start = 20*(lo//20)
    data = B*(-start//20)+DEFECT
    j = lo-start
    altered = data[:j+1]+standard[1][1:]+data[j+length:]
    _, compared = sample(Row(altered, start, B[::-1], B), points, backend)
    bias = int(standard[0][0] != standard[1][0])
    for n, (s, r) in enumerate(zip(standard, compared)):
        assert s[1:] == standard[n%2][1:]
        assert r[1:] == standard[1-n%2][1:]
        bit, other = int(s[0]), int(r[0])
        assert other == (bit ^ (n%2))
        if n < visits:
            assert int(standard[n+1][0]) == (bit ^ bias ^ (n%2))
        yield n*period, s[1:], bit, r[1:], other

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("launches", type=int, nargs="?", default=8)
    edit = parser.add_mutually_exclusive_group()
    edit.add_argument("--carry", type=int, help="swap this digit block in a copy")
    edit.add_argument("--flip", type=int, help="diagnostic edit at this digit")
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx2", "avx512", "scalar", "python"])
    args = parser.parse_args()
    if args.launches < 1 or (args.flip is not None and args.flip < 0):
        parser.error("use a positive launch count and a nonnegative digit index")
    verify()
    if args.carry is not None:
        if args.carry < 0:
            parser.error("use a nonnegative digit index")
        print("    tick  block  target  edited  target")
        for tick, source, target, edited, other in carry(args.carry, args.launches, args.backend):
            print(f"{tick:8d}  {source:>5}   {target:5d}  {edited:>6}   {other:5d}")
    elif args.flip is not None:
        print("    tick      site  ordinary  edited")
        for t, a, b, c in intervene(args.flip, args.launches):
            print(f"{t:8d}  {a:8d}       {b}        {c}")
    else:
        print(" launch  digit  tap     tick     site  bit  left  write")
        for k, i, d, t, a, b, y, out in replay(args.launches, args.backend):
            print(f"{k:7d}  {i:5d}  {d:3d}  {t:7d}  {a:7d}   {b}     {y}     {out}")
