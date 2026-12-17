"""Two recurring writes and an address chosen by a reloaded B in Rule 30.

The short replay runs a complete return for every visit. At a long
distance only the local observations are replayed. Select a return
mode there to exercise one case of the universal table in Lean.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.forward.balance.forward_balance import remap, short as balance_block, twice
from research.forward.reach.forward_reach import program, toggle
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, push, text
from research.general.rule30.rule30 import Row

M = (1 << 32)-1


def low_action(u, v):
    """Apply one contact return to each input of three truth tables."""
    return tuple(remap(u, w & 255)*0x01010101 for w in v)


def stream(y, site, last):
    """All 32 raw contact settings above a directly stepped prefix."""
    x = direct(program(y, 1), site, (site-39)//2)
    mask = (1 << site)-1
    a, b, c, d, e = 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000
    for _ in range(last+1):
        yield a, b, c, d, e
        p, q = M*(x >> (site-1) & 1), M*(x >> (site-2) & 1)
        a, b, c, d, e = a ^ (p | q), b ^ (a | p), c ^ (a | b), d ^ (b | c), e ^ (c | d)
        x = push(x) & mask


def later(times, t, bound):
    pos = bisect_right(times, t)
    return times[pos] if pos < len(times) else bound+1


def toggles(rows, mux):
    """Find a pair of dates giving exactly one higher toggle for all inputs."""
    pending = defaultdict(list)
    for t, (a, b, c, d, e) in enumerate(rows):
        for w, s, g in pending.get((d, e), ()):
            yield w, t, s, g
        for s in range(2 if mux else 1):
            q = a ^ (s*M)
            bit = ((q & b) | ((q ^ M) & c)) if mux else b
            for g in (0, 1):
                p = bit ^ (g*M)
                pending[d ^ p, e ^ p ^ M].append((t, s, g))


@dataclass(frozen=True)
class Plan:
    load: int
    write: int
    route: int
    reload: int
    second: int
    test: int
    first_sign: int
    swap: int
    next_sign: int
    second_sign: int
    test_sign: int
    endings: tuple
    source: int
    target: int
    echo_swap: int
    echo_sign: int


def candidates(rows, bound):
    """Find a common sweep for each group of eight return modes."""
    triples = defaultdict(list)
    tests = defaultdict(list)
    for t, (a, b, c, d, _) in enumerate(rows):
        triples[a, b, c].append(t)
        tests[a, b, d].append(t)
    for w, t, sign, swap in toggles(rows, True):
        a, b, c = rows[w][:3]
        q = a ^ (sign*M)
        low = q, b ^ q, c ^ q ^ M
        times = triples[low]
        if not times or times[0] >= w:
            continue
        flip = int(low_action(0, low)[1] == low[1])
        results = [low_action(2*j+flip, low) for j in range(8)]
        for h, v in product(range(2), repeat=2):
            f = later(triples[q ^ M ^ (h*M), b, c], t, bound)
            for y in triples[q ^ M ^ (v*M), low[1] ^ M, low[2] ^ M]:
                if y <= f:
                    continue
                a1, b1, c1, d1 = rows[y][:4]
                read = (q & c1) | ((q ^ M) & b1)
                for inv in (0, 1):
                    z = later(tests[a1, b1, d1 ^ read ^ (inv*M)], y, bound)
                    if z > bound:
                        continue
                    ends = tuple(later(triples[r], z, bound) for r in results)
                    if max(ends) <= bound:
                        yield flip, (max(ends), (times[0], w, t, f, y, z, sign, swap, h, v, inv), ends)


@lru_cache(4)
def plans(y, site, bound=2099, last=2128):
    """Rebuild the dates using only prefix evolution and truth tables."""
    if site < 39 or not 0 < bound <= last:
        raise ValueError("Invalid site or search window")
    rows = list(stream(y, site, last))
    options = [[], []]
    for flip, data in candidates(rows[:bound+1], bound):
        options[flip].append(data)
    echoes = list(toggles(rows, False))
    found = []
    for flip in range(2):
        if not options[flip]:
            found.append(None)
            continue
        _, spec, ends = min(options[flip])
        low = rows[spec[0]][:3]
        a, b, c = low
        codes = []
        for i, finish in enumerate(ends):
            mode = 2*i+flip
            post = low_action(mode, low)
            if post[:2] != (a ^ M, b ^ M):
                raise AssertionError(("wrong phase", low, post))
            (rule,) = [(finish, r, bias) for r, bias in product(range(2), repeat=2)
                       if post[2] == c ^ (M*bias) ^ (b*r) ^ (a*(r ^ twice(mode)))]
            codes.append(rule)
        routes = [(i, j, swap, int(rows[i][1] != b)) for i, j, _, swap in echoes
                  if rows[i][1] in (b, b ^ M)]
        echo = min(routes, key=lambda e: (e[3], int(e[0] < spec[0]), e[1]), default=None)
        found.append(Plan(*spec, tuple(codes), *echo) if echo else None)
    return tuple(found)


@dataclass(frozen=True)
class Station:
    y: int
    site: int
    mode: int
    plan: Plan

    @property
    def flight(self):
        return (self.site-39)//2

    @property
    def finish(self):
        return self.plan.endings[self.mode//2][0]

    def dates(self):
        p = self.plan
        return tuple(self.flight+t for t in (p.load, p.write, p.route, p.reload,
                     p.second, p.test, self.finish, p.source, p.target))

    def change(self, a, b):
        _, slope, bias = self.plan.endings[self.mode//2]
        return bias ^ (slope & b) ^ ((slope ^ twice(self.mode)) & a)

    def request(self, first, second):
        """Program two successive destinations. One means D and zero means E."""
        b = 1 ^ first ^ self.plan.swap
        return 1, b, 1 ^ second ^ self.plan.swap ^ self.change(1, b)

    def install(self, data):
        """Set ABC at first load and DE at first write."""
        if len(data) != 5 or any(v not in (0, 1) for v in data):
            raise ValueError("Supply five bits in ABCDE order")
        x = program(self.y, 1)
        for i, v in enumerate(data):
            t = self.flight+(self.plan.load if i < 3 else self.plan.write)
            j = self.site+i
            x |= (v ^ (direct(x, j+1, t) >> j)) << j
        return x

    def cells(self, x):
        return bits(x >> self.site, 5)

    def run(self, x, t):
        return direct(x, self.site+6, t)


def locate(y, site, mode, bound=2099, last=2128):
    if not 0 <= mode < 16:
        raise ValueError("The contact return mode must fit in four bits")
    p = plans(y, site, bound, last)[mode & 1]
    if p is None:
        raise ValueError("No common schedule in this search window")
    return Station(y, site, mode, p)


def far(y, extra, mode):
    if extra < 0:
        raise ValueError("Supply a nonnegative extra distance")
    return locate(y, 12840+extra, mode)


def short(y, exponent):
    e, b = balance_block(y, exponent)
    return e, locate(y, b.site, b.mode, 4096, 4096)


@dataclass(frozen=True)
class Visit:
    load: tuple
    first: tuple
    route: tuple
    reload: tuple
    second: tuple
    test: tuple
    finish: tuple
    source: tuple
    target: tuple

    @property
    def primary(self):
        return self.first[3] ^ self.route[3]

    @property
    def echo(self):
        return self.source[3] ^ self.target[3]

    def verify(self, s):
        p = s.plan
        a, b, c = self.load[:3]
        u, v = self.first, self.second
        if (u[0] ^ p.first_sign != a or u[1:3] != toggle((b, c), a) or
                self.route[3:] != toggle(u[3:], u[2-a] ^ p.swap)):
            raise AssertionError(("first sweep", s, self))
        if (self.reload[1:3] != u[1:3] or self.reload[0] ^ p.next_sign != 1-a or
                v[1:3] != toggle(u[1:3], 1-a) or v[0] ^ p.second_sign != 1-a or
                self.test[:2] != v[:2] or self.test[3] != v[3] ^ v[1+a] ^ p.test_sign):
            raise AssertionError(("second sweep", s, self))
        if (self.finish[:3] != (1-a, 1-b, c ^ s.change(a, b)) or
                self.source[1] != b ^ p.echo_sign or
                self.target[3:] != toggle(self.source[3:], self.source[1] ^ p.echo_swap)):
            raise AssertionError(("finish", s, self))


def operation(x, s, compare=True):
    """Sample one operation and, separately, the effect of single-site edits."""
    times = s.dates()
    now, samples = 0, {}
    for t in sorted(set(times)):
        x = s.run(x, t-now)
        samples[t] = x
        now = t
    record = Visit(*(s.cells(samples[t]) for t in times))
    record.verify(s)
    if compare:
        for i in (1, 2):
            z = samples[times[1]] ^ (1 << (s.site+i))
            alt = s.cells(s.run(z, times[2]-times[1]))
            changed = int(i == 2-record.load[0])
            if alt[3:] != toggle(record.first[3:], record.primary ^ changed):
                raise AssertionError(("diagnostic", i, s))
            new = s.cells(s.run(z, times[3]-times[1]))
            if new[1:3] != s.cells(z)[1:3]:
                raise AssertionError(("reload", i, s))
    return record


def visits(s, exponent, data, count):
    if exponent < 18 or count < 1 or max(s.dates()) >= 1 << exponent:
        raise ValueError("Use a positive count and suitable direct exponent")
    x = s.install(data)
    out = []
    for k in range(count):
        v = operation(x, s)
        if k:
            old = out[-1]
            if (v.load[:3] != old.finish[:3] or old.echo == v.echo or
                    v.echo != old.second[1] ^ s.plan.echo_swap ^ s.plan.echo_sign):
                raise AssertionError(("return", s, k, old, v))
        elif v.load[:3]+v.first[3:] != data:
            raise AssertionError(("compiler", s, data))
        out.append(v)
        if k+1 < count:
            x = s.run(x, 1 << exponent)
    return tuple(out)


def check_native(x, s, record):
    """Direct physical-coordinate confirmation of the two local choices."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    row = Row(bin(x)[2:], 1-x.bit_length())
    times = s.dates()
    order = sorted(set(times))
    queries = [(t, t-s.site-4, 5) for t in order]
    name, raw = sample(row, queries)
    lookup = dict(zip(order, raw))
    values = Visit(*(bits(int(lookup[t], 2), 5) for t in times))
    if values != record:
        raise AssertionError(("native", name, values, record))
    _, w, r, u, _, _, _, a, b = times
    for j in (1, 2):
        _, result = sample(row, [(t, t-s.site-4, 5) for t in (r, u)],
                           flip=(w, w-s.site-j))
        changed = int(j == 2-record.load[0])
        if (bits(int(result[0], 2), 5)[3:] != toggle(record.first[3:], record.primary ^ changed)
                or bits(int(result[1], 2), 5)[1:3] != toggle(record.first[1:3], 2-j)):
            raise AssertionError(("native edit", j, result))
    _, result = sample(row, [(b, b-s.site-4, 5)], flip=(a, a-s.site-1))
    if bits(int(result[0], 2), 5)[3:] != toggle(record.source[3:], 1-record.echo):
        raise AssertionError(("native echo", result))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--y", type=int, choices=(0, 1), default=1)
    parser.add_argument("--exponent", type=int, default=18)
    parser.add_argument("--visits", type=int, default=5)
    parser.add_argument("--far", type=int, metavar="EXTRA")
    parser.add_argument("--mode", type=int, choices=range(16), default=0)
    parser.add_argument("--data", default="10000", help="ABC at load and DE at first write")
    parser.add_argument("--choices", help="override ABC with two requested D or E choices")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if len(args.data) != 5 or set(args.data)-{"0", "1"}:
        parser.error("Supply five bits in ABCDE order")
    if args.far is None:
        if args.visits < 1 or args.exponent < 18:
            parser.error("Use positive visits and an exponent of at least 18")
        e, s = short(args.y, args.exponent)
    else:
        if args.far < 0:
            parser.error("Use a nonnegative extra distance")
        s = far(args.y, args.far, args.mode)
    data = tuple(map(int, args.data))
    if args.choices is not None:
        if len(args.choices) != 2 or set(args.choices)-{"D", "E"}:
            parser.error("Request two destinations using D and E")
        data = s.request(*(int(t == "D") for t in args.choices))+data[3:]
    if args.far is None:
        rows = visits(s, e, data, args.visits)
        print(f"Direct short run, period 2^{e}")
    else:
        rows = [operation(s.install(data), s)]
        print("Long-distance local replay for one specified mode")
    print(f"First ray {s.site}, mode {s.mode}, dates {s.dates()}")
    print("visit   ABC   write BC    DE      reload BC   other BC   finish ABC   written B")
    for k, v in enumerate(rows):
        print(f"{k:5}   {text(v.load[:3])}      {text(v.first[1:3])}      "
              f"{text(v.first[3:])}→{text(v.route[3:])}      {text(v.reload[1:3])}        "
              f"{text(v.second[1:3])}          {text(v.finish[:3])}            {v.second[1]}")
    print("First write destinations", "".join("ED"[v.primary] for v in rows))
    print("B-selected destinations ", "".join("ED"[v.echo] for v in rows))
    if args.native:
        print("Local physical replay", check_native(s.install(data), s, rows[0]))


if __name__ == "__main__":
    main()
