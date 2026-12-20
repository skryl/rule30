"""Compare a literal heartbeat, inverse-scan samples and an eight-rule source.

The finite detector replay does not establish permanent silence. The Lean
proof uses the closed state sets reconstructed by closure() below.
"""
from argparse import ArgumentParser
from collections import deque

from research.general.grid_wire.grid_wire import run
from research.general.ring_scan.ring_scan import passes
from research.track.spool.track_spool import X, Y, epoch

WEST = (125, 1, 67, 38)
X_PAIR = X[0] + X[1]
Y_PAIR = Y[0] + '0000' + (Y[0] + Y[1]) * 2 + '0000'


def patch(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError('Use two bits')
    return 1797 + (a << 3) + (b << 5)


def seed(a, b):
    word = patch(a, b)
    return lambda j: int(j % 7 != 6) if j <= 0 else (word >> (j - 1)) & 1


def closure():
    """Exact closure of the 13-bit east prefix allowing either next bit."""
    pending = deque([(0, patch(1, 1))])
    seen = [set() for _ in WEST]
    while pending:
        phase, q = pending.popleft()
        if q in seen[phase]:
            continue
        seen[phase].add(q)
        w = WEST[phase]
        after = (phase + 1) % 4
        if ((w >> 1) ^ (w | q) ^ WEST[after]) & 1:
            raise AssertionError((phase, q, 'broken west interface'))
        for bit in range(2):
            word = (bit << 13) | q
            r = ((word << 1) | (w & 1)) ^ (word | (word >> 1))
            pending.append((after, r & 8191))
    return tuple(map(sorted, seen))


def trace(a, b, until=16, cut=False):
    """Pairs at -1,0 from exact cones. The optional cut flips site 4 once."""
    if until < 2:
        raise ValueError('The gate occurs at tick two')
    it = run(seed(a, b), until, -1, 4)
    pairs = []
    for t in range(until + 1):
        r = next(it) if t <= 2 else r.step()
        if t == 2:
            if cut:
                r = r.flip(4)
            gate = r[4]
        pairs.append((r[-1], r[0]))
    return gate, tuple(pairs)


def start(a, b, width, cut=False):
    """Actual tick-two row counted from site 15 westward, blank east."""
    at = seed(a, b)
    word = tuple(at(13 - i) for i in range(width))
    for _ in range(2):
        word = tuple(x ^ ((word[i-1] if i >= 1 else 0) | (word[i-2] if i >= 2 else 0))
                     for i, x in enumerate(word))
    if cut:
        if width <= 11:
            raise ValueError('Short prefix misses the gate')
        word = word[:11] + (word[11] ^ 1,) + word[12:]
    return word


def pins(y):
    """Increasing positions, one for each padding zero and each high."""
    offsets = (7, 11) if y else (9, 12)
    return tuple(48 + 14 * j + offsets[int(v)]
                 for j, v in enumerate(Y_PAIR if y else X_PAIR))


def sample(a, b, n, y, cut=False):
    """Reconstruct a finite prefix at absolute tick 2^width - (2 + y)."""
    if n <= 0:
        raise ValueError('Choose a positive number of record slots')
    width = 64 + (1344 if y else 672) * n
    row = passes(start(a, b, width, cut), 4 + int(y))
    positions = pins(y)
    stride = 672 if y else 224
    word = ''.join(str(row[i * stride + j]) for i in range(n) for j in positions)
    return word, 4 * row[59 if y else 60]


def source(a, b, rounds):
    tape, phase = X[0] + X[a] + X[0] + X[b], 4
    pops = 0
    for k in range(rounds):
        for y in (False, True):
            yield k, y, tape, phase, pops
            pops += len(tape)
            tape, phase = epoch(tape, phase)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('inputs', choices=('00', '01', '10', '11'))
    parser.add_argument('--round', type=int, default=7, dest='k')
    parser.add_argument('--cut', action='store_true', help='diagnostic flip on 11 only')
    args = parser.parse_args()
    if not 0 <= args.k <= 10 or (args.cut and args.inputs != '11'):
        parser.error('Use rounds 0 to 10 and apply --cut only to 11')
    a, b = map(int, args.inputs)
    gate, pairs = trace(a, b, cut=args.cut)
    print('Gate at tick 2', gate)
    print('Site 0', ''.join(str(p[1]) for p in pairs))
    first = next((t for t, p in enumerate(pairs) if p == (0, 0)), None)
    print('First 00 at tick', first if first is not None else 'absent through tick 16')
    print('Protected prefix counts', tuple(map(len, closure())))
    for k, y, tape, phase, pops in source(a, b, args.k + 1):
        if k != args.k:
            continue
        n = 2 << k
        row, actual = sample(a, b, n, y, args.cut)
        observed = row if '1' in row else ''
        expected = not args.cut and (args.inputs == '11' or k >= 7)
        if expected and (observed, actual) != (tape, phase):
            raise AssertionError((k, y, actual, phase, len(observed), len(tape)))
        print('Y' if y else 'X', 'pops', pops, 'source bits', len(tape),
              'measured bits', len(observed), 'phase', actual,
              'verified comparison' if expected else 'outside the correspondence')


if __name__ == '__main__':
    main()
