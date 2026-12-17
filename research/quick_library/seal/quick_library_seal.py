"""Replay conditional retention and repeated reads on the period-nine background."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.general.orbits import orbits
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary


PERIOD = 4608
PLATE = 0x181


def field(i):
    return PLATE >> (i % 9) & 1


def patch(lo, cells):
    left = ''.join(str(field(lo-1-j)) for j in range(9))
    right = ''.join(str(field(lo+len(cells)+j)) for j in range(9))
    return Row(cells, lo, left, right)


def word(text, size):
    if len(binary(text)) != size:
        raise ValueError(f'expected {size} bits')
    return tuple(map(int, text))


def show(values):
    return ''.join(map(str, values))


def flip(x):
    a, b, c = x
    return 1-a, b ^ (1-a), c ^ a


def mix(x):
    a, b, c = x
    return a, b, b ^ c


def branch(x):
    a, b, c = x
    return a, b, c ^ (a & b)


def upper(i, j):
    return bits(0x86FC | (i << 12) | (j << 14), 16)


def initial(commands, data):
    i, j = word(commands, 2)
    word(data, 4)
    return patch(-3, data[::-1] + upper(i, j))


def commit(q, data):
    a, b, c, d = data
    if not q:
        return data
    return flip((a, b, c)) + (d ^ ((1-a) | (b == c)),)


def _verify(x, observations, backend):
    expected = sorted(observations)
    method, samples = orbits.sample(x, [(t, t+r, len(s)) for t, r, s in expected], backend)
    for (t, r, s), value in zip(expected, samples, strict=True):
        if value != s:
            raise AssertionError((t, r, s, value))
    return method


def replay(commands='01', data='0000', rounds=4, diagnostic=False, backend='auto'):
    """All locations are actual cells on the original orbit until the optional tests."""
    if rounds < 1:
        raise ValueError('expected at least one visit')
    x = initial(commands, data)
    i, j = word(commands, 2)
    q = (1-i) & j
    state = word(data, 4)
    observations, visits = [], []
    for m in range(rounds):
        t = PERIOD*m
        a, b, c, d = state
        v = flip((a, b, c))
        new = commit(q, state)
        observations += [
            (t, -3, show(state)[::-1] + upper(i, j)),
            (t+6, -2, show(v)[::-1]),
            (t+9, -2, str(1-branch(v)[2])),
            (t+12, -2, str(mix(v)[2] ^ i)),
            (t+12, 2, str(q)),
            (t+14, -1, str(v[1] ^ q)),
            (t+28, 0, str(new[0])),
            (t+95, 1, str(q)),
        ]
        relay = None
        if q and not a:
            u = 1-b, c, d ^ (b & (1-c))
            w = flip(u)
            relay = (u, w)
            for lag, value in ((43, u), (109, w), (179, mix(w)), (222, branch(w))):
                observations.append((t+lag, -3, show(value)[::-1]))
        visits.append((t, state, v, new, relay))
        state = new
    observations.append((PERIOD*rounds, -3, show(state)[::-1] + upper(i, j)))
    method = _verify(x, observations, backend)
    if diagnostic:
        # Each diagnostic starts again at the original input and makes one change.
        _, result = orbits.sample(x, [(PERIOD, PERIOD, 1)], backend, flip=(95, 96))
        assert result == [str(1-visits[0][3][0])]
        for t, _, _, _, relay in visits:
            if relay is not None:
                u, w = relay
                checks = [(t+43, t+41, 2), (t+109, t+107, 1)]
                _, result = orbits.sample(x, checks, backend, flip=(t+6, t+5))
                assert result == [show((u[1], 1-u[0])), str(1-w[1])]
                break
    return method, visits


@dataclass(frozen=True)
class Station:
    """Finite examples found by direct search on the first few levels."""
    level: int
    trigger: int
    ray: int
    offsets: tuple[int, int, int, int]
    mode: str

    @property
    def p(self):
        return 72 << self.level

    def next(self, x):
        a, b, c = x
        if self.mode == 'first':
            return flip(x)
        if self.mode == 'second':
            return 1-a, 1-b, c ^ a
        return 1-a, 1-b, 1-c


SITES = (
    Station(7, 1, -18, (417, 3449, 4609, 8222), 'second'),
    Station(8, 1, -20, (1560, 2570, 8532, 11535), 'first'),
    Station(8, 3, -17, (7921, 8649, 9573, 12534), 'both'),
)


@lru_cache(maxsize=12)
def _probe(site, live):
    """Independent 8-lane prefix calculation with nine background bits at the east."""
    j, r = site.trigger, site.ray
    width = j+9-r
    mask = (1 << width)-1
    z = sum(field(r+1+k) << k for k in range(width)) ^ (live << (j-1-r))
    original = z
    a, b, c = 0xAA, 0xCC, 0xF0
    out = []
    for t in range(site.p+1):
        if t in site.offsets or t == site.p:
            out.append(tuple(tuple(w >> i & 1 for w in (a, b, c)) for i in range(8)))
        if t == site.p:
            break
        a, b, c = a ^ (255 if z & 3 else 0), b ^ (255 if z & 1 else a), c ^ (a | b)
        z |= ((z >> (width-9)) & 3) << width
        z = (z ^ ((z >> 1) | (z >> 2))) & mask
    assert z == original
    return tuple(out)


def verify_site(site):
    first, second = _probe(site, False), _probe(site, True)
    assert first[:4] == second[:4]
    assert len(set(first[0])) == 8
    for lane, state in enumerate(first[0]):
        write = flip(state)
        assert tuple(first[k][lane] for k in (1, 2, 3)) == (write, mix(write), branch(write))
        raw = tuple(lane >> j & 1 for j in range(3))
        assert first[4][lane] == raw
        later = sum(b << j for j, b in enumerate(second[4][lane]))
        assert second[0][later] == site.next(state)
    return first[0]


def program(site, live, state=None):
    if live not in (0, 1):
        raise ValueError('expected one trigger bit')
    lo = site.ray-2
    cells = [field(i) for i in range(lo, site.trigger+1)]
    cells[-1] ^= live
    if state is not None:
        lane = verify_site(site).index(word(state, 3))
        cells[:3] = (lane >> 2, lane >> 1 & 1, lane & 1)
    return patch(lo, show(cells))


def replay_site(site, live=1, state=None, rounds=2, backend='auto', diagnostic=False):
    if rounds < 1:
        raise ValueError('expected at least one visit')
    x = program(site, live, state)
    lane = sum(x[site.ray-i] << i for i in range(3))
    y = verify_site(site)[lane]
    observations, visits = [], []
    for m in range(rounds):
        t = m*site.p
        w = flip(y)
        for k, value in zip(site.offsets, (y, w, mix(w), branch(w)), strict=True):
            observations.append((t+k, site.ray-2, show(value)[::-1]))
        visits.append((t+site.offsets[0], y, w, w[1+y[0]]))
        y = site.next(y) if live else y
    last = rounds*site.p+site.offsets[0]
    observations.append((last, site.ray-2, show(y)[::-1]))
    method = _verify(x, observations, backend)
    if live and diagnostic:
        k = site.offsets[1]
        marked = site.ray-1-visits[0][1][0]
        windows = [(t, t+site.ray-2, 1) for t in range(site.offsets[2], last, site.p)]
        _, values = orbits.sample(x, windows, backend, flip=(k, k+marked))
        assert values == [str(1-mix(w)[2]) for _, _, w, _ in visits]
    return method, visits


def linked(backend='auto'):
    """Follow the same one-cell seed at two adjacent scales."""
    a, b = SITES[:2]
    x, y = program(a, True), program(b, True)
    assert all(x[i] == y[i] for i in range(b.ray-2, b.trigger+1))
    method, parent = replay_site(a, rounds=4, backend=backend)
    _, child = replay_site(b, rounds=4, backend=backend)
    # Address one writes the lower record on the very ray used at the next level.
    pair = [v for v in parent if v[1][0]]
    assert len(pair) == 2
    offset = 1 if child[1][1][0] == pair[0][-1] else 2
    for j, (t, _, _, value) in enumerate(pair):
        assert child[j+offset][1][0] == value
        wt = t+a.offsets[1]-a.offsets[0]
        rt = child[j+offset][0]
        assert wt < rt
        _, seen = orbits.sample(x, [(rt, rt+b.ray, 1)], backend, flip=(wt, wt+b.ray))
        assert seen[0] == str(1-value)
    return method, offset


def check(backend='auto'):
    for data in product('01', repeat=6):
        method, _ = replay(''.join(data[:2]), ''.join(data[2:]), 2, True, backend)
    for site in SITES:
        verify_site(site)
        for live in (0, 1):
            replay_site(site, live, '010', 2, backend, True)
    return method, linked(backend)[1]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('data', nargs='?', default='0000', help='four bits A B C D')
    parser.add_argument('--commands', default='01', help='two physical inputs I J')
    parser.add_argument('--rounds', type=int, default=4)
    parser.add_argument('--diagnostic', action='store_true')
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    if args.check:
        method, lag = check(args.backend)
        print(f'{method} checked 64 literal inputs, three stations and two transfers')
        print(f'The second clock uses visit j + {lag}')
        return
    method, visits = replay(args.commands, args.data, args.rounds, args.diagnostic, args.backend)
    print(method, '   tick   ABCD    write ABC    next ABCD    second BCD')
    for t, old, w, new, relay in visits:
        arrows = ' to '.join(show(x) for x in relay) if relay else ''
        print(f'{t:14}   {show(old)}       {show(w)}          {show(new)}       {arrows}')


if __name__ == '__main__':
    main()
