"""Replay the entrance half adder, moving comparison and four-cell receivers."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.orbits import orbits
from research.quick_library.courier.quick_library_courier import command, launch
from research.quick_library.seal.quick_library_seal import field, flip, patch, show, word


PERIOD = 1152
TICKS = (0, 78, 142, 160, 576, 654, 718, 736, 740, 758, 759, 760, PERIOD)
NOMINAL = tuple(0x10E07 >> (16-i) & 1 for i in range(13))

# Observation dates only. Index by the ray's residue and two incoming bits.
# Entries are load, write, first XOR, its sign, and six ways to read a previous
# write. Each of the latter has reload, second XOR, its sign and joint read.
DATES = {
    (0, 0, 0): (29, 41, 75, 0, [(77, 89, 0, 96), (75, 107, 0, 107), (115, 123, 1, 130), (79, 91, 0, 114), (93, 101, 0, 108), (75, 137, 0, 146)]),
    (1, 0, 0): (6, 32, 100, 0, [(100, 104, 0, 147), (112, 120, 0, 121), (120, 124, 0, 129), (108, 114, 1, 116), (100, 106, 0, 114), (136, 146, 1, 146)]),
    (2, 0, 0): (4, 40, 46, 0, [(46, 50, 0, 65), (54, 56, 0, 57), (100, 112, 0, 120), (48, 54, 0, 58), (50, 60, 0, 60), (46, 72, 0, 92)]),
    (3, 0, 0): (0, 56, 80, 0, [(104, 108, 0, 109), (80, 84, 0, 94), (84, 94, 0, 98), (80, 102, 0, 120), (86, 98, 0, 105), (82, 116, 0, 131)]),
    (4, 0, 0): (19, 45, 51, 0, [(51, 63, 0, 79), (53, 55, 0, 60), (95, 105, 0, 120), (103, 113, 0, 115), (73, 75, 0, 77), (51, 57, 0, 63)]),
    (5, 0, 0): (32, 54, 60, 0, [(60, 90, 0, 91), (62, 72, 0, 82), (110, 118, 0, 118), (68, 96, 0, 103), (64, 66, 0, 71), (60, 66, 1, 87)]),
    (6, 0, 0): (1, 25, 47, 0, [(47, 51, 0, 75), (55, 57, 0, 57), (49, 61, 0, 62), (57, 73, 0, 78), (47, 69, 0, 98), (55, 79, 0, 85)]),
    (7, 0, 0): (3, 17, 49, 0, [(49, 53, 0, 58), (59, 63, 0, 68), (63, 67, 0, 87), (49, 115, 0, 119), (61, 75, 0, 102), (51, 89, 0, 96)]),
    (8, 0, 0): (74, 86, 96, 0, [(96, 102, 0, 103), (98, 122, 0, 123), (110, 130, 0, 149), (106, 118, 0, 121), (138, 144, 1, 147), (96, 104, 0, 108)]),
    (9, 0, 0): (6, 38, 68, 0, [(70, 130, 0, 131), (68, 88, 0, 92), (106, 112, 0, 122), (84, 128, 0, 134), (72, 74, 0, 76), (68, 124, 0, 153)]),
    (10, 0, 0): (1, 69, 125, 0, [(135, 137, 1, 137), (125, 137, 0, 143), (143, 149, 1, 158), (133, 149, 0, 155), (129, 131, 0, 135), (125, 131, 1, 153)]),
    (11, 0, 0): (3, 23, 39, 0, [(39, 43, 0, 50), (51, 59, 0, 70), (45, 47, 0, 47), (39, 53, 0, 54), (73, 103, 0, 110), (69, 71, 0, 77)]),
    (12, 0, 0): (16, 60, 68, 0, [(72, 82, 0, 85), (68, 74, 0, 81), (104, 108, 0, 137), (72, 76, 0, 78), (68, 96, 0, 96), (106, 124, 0, 131)]),
    (0, 0, 1): (28, 54, 62, 0, [(64, 66, 0, 94), (62, 74, 0, 74), (72, 76, 0, 93), (106, 126, 0, 126), (62, 68, 0, 70), (78, 84, 0, 91)]),
    (1, 0, 1): (46, 58, 70, 0, [(72, 86, 0, 93), (70, 78, 0, 82), (74, 106, 0, 110), (78, 84, 0, 91), (70, 80, 0, 101), (102, 120, 0, 126)]),
    (2, 0, 1): (4, 26, 78, 0, [(88, 94, 0, 107), (78, 102, 0, 103), (88, 106, 0, 128), (78, 86, 0, 93), (84, 90, 0, 90), (136, 138, 0, 147)]),
    (3, 0, 1): (17, 39, 59, 0, [(67, 71, 0, 82), (59, 63, 0, 68), (59, 81, 0, 101), (83, 97, 0, 118), (95, 117, 0, 130), (61, 67, 0, 69)]),
    (4, 0, 1): (37, 97, 107, 0, [(107, 125, 0, 134), (117, 137, 0, 139), (129, 141, 0, 144), (143, 155, 0, 155), (119, 133, 0, 141), (107, 113, 1, 113)]),
    (5, 0, 1): (37, 87, 93, 0, [(93, 103, 0, 126), (95, 135, 0, 141), (133, 141, 0, 145), (101, 113, 0, 120), (103, 109, 0, 118), (93, 145, 0, 153)]),
    (6, 0, 1): (3, 9, 17, 0, [(25, 35, 0, 51), (17, 21, 0, 36), (19, 29, 0, 30), (31, 59, 0, 64), (17, 23, 0, 39), (53, 63, 0, 70)]),
    (7, 0, 1): (16, 82, 88, 0, [(88, 124, 0, 130), (90, 94, 0, 100), (126, 132, 0, 143), (110, 112, 0, 119), (94, 96, 0, 98), (88, 138, 0, 158)]),
    (8, 0, 1): (55, 61, 67, 0, [(67, 71, 0, 80), (87, 91, 0, 92), (77, 93, 0, 97), (69, 75, 0, 78), (71, 97, 0, 103), (67, 79, 0, 80)]),
    (9, 0, 1): (11, 49, 67, 1, [(73, 95, 1, 107), (67, 77, 1, 91), (127, 133, 1, 134), (67, 77, 1, 95), (75, 81, 1, 83), (79, 91, 1, 93)]),
    (10, 0, 1): (16, 32, 52, 0, [(56, 106, 0, 110), (52, 58, 0, 59), (70, 106, 0, 109), (100, 106, 1, 126), (52, 60, 0, 71), (62, 88, 0, 91)]),
    (11, 0, 1): (17, 29, 35, 0, [(35, 39, 0, 54), (55, 75, 0, 86), (41, 51, 0, 51), (37, 59, 0, 60), (39, 55, 0, 57), (35, 89, 0, 103)]),
    (12, 0, 1): (14, 20, 50, 0, [(50, 80, 0, 85), (52, 54, 0, 54), (50, 70, 0, 72), (58, 60, 0, 65), (90, 108, 0, 131), (56, 64, 0, 74)]),
    (0, 1, 0): (2, 18, 56, 0, [(58, 62, 0, 69), (56, 134, 0, 135), (82, 86, 0, 88), (66, 72, 0, 81), (56, 68, 0, 68), (90, 92, 0, 102)]),
    (1, 1, 0): (30, 62, 70, 0, [(70, 74, 0, 74), (78, 80, 0, 80), (78, 82, 0, 95), (100, 104, 0, 106), (94, 116, 0, 130), (70, 108, 0, 108)]),
    (2, 1, 0): (27, 35, 83, 0, [(83, 101, 0, 114), (97, 115, 0, 124), (101, 113, 0, 115), (97, 105, 0, 107), (83, 99, 0, 126), (87, 91, 0, 94)]),
    (3, 1, 0): (0, 6, 12, 0, [(12, 18, 0, 21), (14, 32, 0, 42), (32, 46, 0, 58), (20, 62, 0, 66), (40, 42, 0, 44), (12, 18, 0, 37)]),
    (4, 1, 0): (24, 50, 56, 0, [(56, 98, 0, 102), (58, 66, 0, 73), (88, 102, 0, 109), (64, 72, 0, 94), (60, 62, 0, 65), (56, 68, 0, 82)]),
    (5, 1, 0): (4, 84, 92, 0, [(92, 112, 0, 113), (94, 100, 0, 103), (116, 128, 1, 146), (108, 110, 0, 124), (92, 132, 0, 134), (122, 124, 0, 126)]),
    (6, 1, 0): (14, 20, 26, 0, [(26, 40, 0, 45), (28, 32, 0, 32), (38, 52, 0, 56), (46, 90, 0, 92), (80, 94, 0, 105), (26, 36, 0, 47)]),
    (7, 1, 0): (1, 19, 29, 0, [(59, 61, 0, 105), (29, 55, 0, 58), (69, 87, 0, 92), (47, 99, 0, 108), (29, 81, 0, 85), (43, 45, 0, 48)]),
    (8, 1, 0): (44, 88, 102, 0, [(112, 126, 0, 129), (102, 108, 1, 113), (106, 128, 0, 134), (114, 120, 0, 142), (102, 108, 0, 112), (136, 138, 0, 140)]),
    (9, 1, 0): (13, 19, 37, 0, [(37, 41, 0, 49), (47, 51, 0, 54), (37, 77, 0, 86), (79, 99, 0, 131), (43, 45, 0, 75), (39, 133, 0, 133)]),
    (10, 1, 0): (1, 31, 37, 0, [(37, 79, 0, 82), (39, 43, 0, 65), (59, 65, 0, 80), (77, 79, 0, 84), (43, 45, 0, 68), (37, 71, 0, 75)]),
    (11, 1, 0): (8, 14, 46, 0, [(46, 50, 0, 50), (74, 80, 0, 80), (46, 82, 0, 83), (50, 70, 0, 74), (52, 60, 0, 68), (48, 86, 0, 89)]),
    (12, 1, 0): (5, 13, 19, 0, [(19, 37, 0, 43), (21, 57, 0, 59), (33, 59, 0, 68), (37, 39, 0, 50), (41, 55, 0, 60), (19, 47, 0, 77)]),
    (0, 1, 1): (6, 58, 106, 0, [(124, 134, 0, 145), (106, 110, 0, 121), (112, 114, 0, 116), (108, 126, 0, 141), (106, 140, 0, 149), (120, 122, 0, 125)]),
    (1, 1, 1): (16, 78, 84, 0, [(84, 100, 0, 104), (88, 110, 0, 120), (104, 138, 0, 138), (88, 108, 0, 112), (128, 142, 0, 144), (84, 114, 0, 114)]),
    (2, 1, 1): (53, 77, 87, 0, [(87, 91, 0, 126), (99, 105, 0, 110), (89, 105, 0, 131), (95, 97, 0, 99), (87, 111, 0, 113), (91, 101, 0, 109)]),
    (3, 1, 1): (0, 6, 12, 0, [(12, 36, 0, 39), (32, 52, 0, 61), (16, 56, 0, 70), (38, 62, 0, 63), (36, 50, 0, 56), (12, 66, 0, 101)]),
    (4, 1, 1): (17, 75, 83, 0, [(97, 101, 0, 101), (83, 111, 0, 114), (93, 121, 0, 126), (119, 139, 0, 146), (83, 91, 0, 94), (89, 107, 0, 113)]),
    (5, 1, 1): (38, 66, 116, 0, [(116, 128, 0, 129), (118, 120, 0, 137), (128, 132, 0, 135), (122, 126, 1, 145), (138, 142, 0, 148), (116, 150, 0, 151)]),
    (6, 1, 1): (15, 37, 63, 0, [(63, 67, 0, 77), (87, 97, 0, 99), (69, 75, 0, 93), (65, 107, 0, 118), (67, 95, 0, 107), (63, 79, 0, 96)]),
    (7, 1, 1): (18, 74, 86, 0, [(90, 128, 0, 140), (86, 94, 0, 99), (86, 112, 0, 122), (92, 100, 0, 110), (98, 132, 0, 132), (94, 96, 0, 101)]),
    (8, 1, 1): (13, 29, 77, 0, [(77, 97, 0, 98), (79, 83, 0, 86), (113, 143, 0, 153), (77, 97, 0, 99), (81, 83, 0, 85), (91, 125, 0, 134)]),
    (9, 1, 1): (38, 60, 112, 0, [(112, 116, 1, 122), (134, 138, 0, 144), (136, 138, 0, 150), (132, 138, 1, 139), (112, 118, 0, 137), (120, 142, 0, 152)]),
    (10, 1, 1): (12, 52, 70, 0, [(70, 84, 0, 97), (80, 96, 0, 120), (124, 128, 0, 129), (70, 84, 0, 95), (96, 112, 0, 113), (92, 104, 0, 110)]),
    (11, 1, 1): (8, 14, 38, 0, [(46, 58, 0, 59), (38, 42, 0, 44), (62, 66, 0, 71), (68, 98, 0, 120), (38, 44, 0, 50), (64, 74, 0, 85)]),
    (12, 1, 1): (10, 34, 64, 0, [(78, 116, 0, 119), (64, 68, 0, 68), (100, 102, 0, 104), (64, 68, 1, 72), (66, 72, 0, 78), (110, 118, 0, 121)]),
}


def entrance(inputs='00'):
    """Literal C,D on rays 3,2 and a copy of D on 1."""
    c, d = word(inputs, 2)
    return patch(1, show((d, d, c, 0)) + launch('111'))


def _observe(row, windows, backend, edit=None):
    """Windows use a tick and descending moving rays. Flips use physical sites."""
    ordered = sorted(set(windows))
    name, raw = orbits.sample(row, [(t, r+t-w+1, w) for t, r, w in ordered],
                              backend, flip=edit)
    return name, {key: tuple(map(int, value[::-1]))
                  for key, value in zip(ordered, raw, strict=True)}


def _first(actual, expected, r):
    return next((r-i for i, (a, b) in enumerate(zip(actual, expected, strict=True))
                 if a != b), None)


def _scan(raw, start, hops):
    """Compare 64 initial rays, then one moving 13-cell window per hop."""
    tail = [field(i) for i in range(4, -60, -1)]
    found = _first(raw[start, 4, 64], tail, 4)
    for k in range(hops):
        if found is not None:
            break
        r = -60-13*k
        found = _first(raw[start+40+8*k, r, 13], NOMINAL, r)
    w = 64+13*hops
    direct = _first(raw[start, 4, w], [field(4-i) for i in range(w)], 4)
    assert found == direct
    return found


def _probe(start, hops):
    return [(start, 4, 64), (start, 4, 64+13*hops)] + [
        (start+40+8*k, -60-13*k, 13) for k in range(hops)]


@dataclass(frozen=True)
class Entrance:
    start: int
    inputs: tuple[int, int]
    writes: tuple[int, int]
    carry: int
    total: int
    stop: int | None


def replay(inputs='00', rounds=8, hops=4, diagnostic=False, backend='auto'):
    """Run the same initial line for multiple full entrance cycles."""
    if rounds < 1 or hops < 0:
        raise ValueError('positive round count and nonnegative hop count required')
    row = entrance(inputs)
    windows = [(PERIOD*m+t, 4, 4) for m in range(rounds) for t in TICKS]
    for m in range(rounds):
        windows.extend(_probe(PERIOD*(m+1), hops))
    name, raw = _observe(row, windows, backend)
    c, d = word(inputs, 2)
    out = []
    tested = False
    for m in range(rounds):
        t = PERIOD*m
        a, b, w, f, h, i, j, k, l, p, q, s, end = (raw[t+dt, 4, 4] for dt in TICKS)
        assert a == (0, c, d, d) and h[0] == 1
        assert b[:2] == (0, c) and w[:3] == flip(b[:3])
        assert f[3] == w[3] ^ w[1]
        assert i[::2] == (1, d) and j[:3] == flip(i[:3])
        u, v = w[1], j[2]
        assert k[3] == j[3] ^ v and k[1] == u
        assert l[3] == k[3] ^ u and p == (1, u, v, 1)
        assert q[3] == 1-(u | v) == c & d and s[3] == c ^ d
        assert end == (0, u, v, v)
        r = _scan(raw, t+PERIOD, hops)
        if q[3]:
            assert r is None or r <= 0
        else:
            assert r == (3 if u else 2)
        if diagnostic and q[3] and not tested:
            _, altered = _observe(row, _probe(t+PERIOD, hops), backend, (t+759, t+760))
            assert _scan(altered, t+PERIOD, hops) == 1
            tested = True
        out.append(Entrance(t, (c, d), (u, v), q[3], s[3], r))
        c, d = u, v
    return name, out


def comparisons(rounds=6, backend='auto'):
    """Reverse each write or the computed carry, one intervention per trial."""
    if rounds < 1:
        raise ValueError('positive round count required')
    row = entrance('11')
    windows = [(t, 4, 4) for t in (142, 718, 758, 759, 760)]
    for m in range(rounds):
        windows.extend(_probe(PERIOD*(m+1), 2))
    output = {}
    for tick, ray in ((142, 3), (718, 2), (759, 1)):
        name, raw = _observe(row, windows, backend, (tick, tick+ray))
        assert raw[tick, 4, 4][4-ray] == int(ray == 1)
        if ray in (2, 3):
            assert raw[758, 4, 4] == (1, int(ray == 3), 1, 1)
            assert raw[759, 4, 4][3] == 0
            assert raw[760, 4, 4][3] == int(ray == 2)
        else:
            assert raw[758, 4, 4] == (1, 0, 0, 1)
        stops = tuple(_scan(raw, PERIOD*(m+1), 2) for m in range(rounds))
        assert stops[0] == ray
        if ray in (1, 2):
            assert stops == tuple(3 if m%2 else ray for m in range(rounds))
        output[tick] = stops
    return name, output


@dataclass(frozen=True)
class Receiver:
    ray: int
    hop: int
    q: int
    b: int
    start: int
    load: tuple[int, ...]
    write: tuple[int, ...]
    add: int
    prior: tuple[int, ...]


def receiver(inputs='111', hop=108, d=2, raw='1010', diagnostic=False, backend='auto'):
    """Check every possible recall form on one ordinary four-bit receiver."""
    q, b = command(inputs, hop)
    if hop < 108 or not 0 <= d < 13:
        raise ValueError('expected at least 108 hops and a residue from 0 to 12')
    bits = word(raw, 4)
    r, t = -60-13*hop-d, 40+8*hop
    row = patch(r-3, raw[::-1] + show(field(i) for i in range(r+1, 5)) + launch(inputs))
    load, write, read, sign, forms = DATES[d, q, b]
    ticks = {0, load, write, read}
    for see, add, _, pair in forms:
        ticks.update((see, add, pair, pair+1, pair+2))
    windows = [(t+s, r+1, 5) for s in ticks]
    windows.extend(_probe(0, hop+1))
    name, seen = _observe(row, windows, backend)
    stop = _scan(seen, 0, hop+1)
    states = {s: seen[t+s, r+1, 5][1:] for s in ticks}
    x, y, z = (states[s] for s in (load, write, read))
    a = x[0]
    assert a == states[0][0] ^ NOMINAL[d] == bits[0] ^ field(r)
    if a:
        assert stop == r
    else:
        assert stop is None or stop < r
    assert y[:3] == flip(x[:3])
    fresh = y[1+a]
    assert z[3] == y[3] ^ fresh ^ sign
    if diagnostic:
        for target in (0, 1):
            cell = t+read, r-3, 1
            edit = t+write, r+t+write-1-target
            _, trial = _observe(row, [cell], backend, edit)
            assert trial[cell][0] == z[3] ^ (target == a)
    prior = []
    for g, k in product(range(2), repeat=2):
        see, add, neg, pair = forms[k if a else 2+2*g+k]
        assert load < write < read <= see < add <= pair <= 158
        old = (x[1] if a else x[2] ^ (g & x[1])) ^ k
        assert states[see][2-a] == old
        assert states[add][3] == z[3] ^ old ^ neg
        high, addr, c, v, scratch = seen[t+pair, r+1, 5]
        assert high | addr
        assert (c, v) == ((old, fresh) if a else (fresh, old))
        first, second = states[pair+1][3], states[pair+2][3]
        assert first == scratch ^ (old | fresh)
        assert second == first ^ (1-(old & fresh))
        if diagnostic:
            cell = t+add, r-3, 1
            edit = t+see, r+t+see-(2-a)
            _, trial = _observe(row, [cell], backend, edit)
            assert trial[cell][0] != states[add][3]
        prior.append(old)
    return name, Receiver(r, hop, q, b, t, x, y, z[3], tuple(prior))


def check(backend='auto', diagnostic=False):
    """All 52 contact profiles and all 16 different actual four-bit loads."""
    covered = set()
    for i, k, d in product('01', '01', range(13)):
        for state in product('01', repeat=4):
            name, run = receiver(i+'0'+k, 108, d, ''.join(state), diagnostic, backend)
            covered.add((d, run.q, run.b, run.load))
    assert len(covered) == 832
    return name, len(covered)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='?', default='00', help='entrance bits C,D')
    parser.add_argument('--rounds', type=int, default=8)
    parser.add_argument('--hops', type=int, default=4)
    parser.add_argument('--receiver', metavar='IJK', help='literal three-bit courier header')
    parser.add_argument('--hop', type=int, default=108)
    parser.add_argument('--distance', type=int, default=2)
    parser.add_argument('--raw', default='1010')
    parser.add_argument('--diagnostic', action='store_true')
    parser.add_argument('--comparisons', action='store_true')
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    if args.check:
        backend, n = check(args.backend, args.diagnostic)
        print(backend, n, 'receivers and', n*4, 'recall cases passed')
    elif args.comparisons:
        backend, stops = comparisons(args.rounds, args.backend)
        for tick, rays in stops.items():
            print(backend, 'edit at tick', tick, 'first rays', rays)
    elif args.receiver:
        backend, result = receiver(args.receiver, args.hop, args.distance, args.raw,
                                   args.diagnostic, args.backend)
        print(backend, result)
    else:
        backend, results = replay(args.inputs, args.rounds, args.hops, args.diagnostic, args.backend)
        print(backend, 'start CD writes carry sum first-ray')
        for run in results:
            print(run.start, show(run.inputs), show(run.writes), run.carry, run.total,
                  run.stop if run.stop is not None else 'beyond sample')
