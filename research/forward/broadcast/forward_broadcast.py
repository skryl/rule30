"""Replay a freshly computed high bit steering recurring Rule 30 writes.

The short examples use the same 417-cell launch programs as the
long-distance theorem and directly simulate all gaps between visits.
The long replay tests one specified return mode at the first passage.
It never iterates an astronomical period.
"""
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.forward.balance.forward_balance import twice
from research.forward.reach.forward_reach import toggle
from research.forward.switch.forward_switch import M, low_action
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, pack, passes, push, text
from research.general.rule30.rule30 import Row


DRIVER = 0xda52648000000000
FIRST = 24039


def validate(word):
    if len(word) != 5 or any(b not in (0, 1) for b in word):
        raise ValueError("Supply ABCDE as five bits")


@lru_cache(None)
def header():
    return direct(1, 12801, 6400) >> (12801-400)


def packet(word):
    """The standard row at tick 26, with E at ray 68."""
    return direct(DRIVER, 64, 26) | pack(word) << 64 | header() << 69


def initial(data):
    """Set ABC at tick zero and DE at six. Prepare the fixed upper 400 bits."""
    validate(data)
    x = DRIVER | pack(data[:3]) << 64
    for j, v in enumerate(data[3:], 67):
        x |= (v ^ (direct(x, j+1, 6) >> j)) << j
    goal = direct(x, 69, 26) | header() << 69
    seed = pack(passes(bits(goal, 469), 26))
    if seed.bit_length() != 417 or seed % (1 << 69) != x or direct(seed, 469, 26) != goal:
        raise AssertionError("Invalid preparation")
    return seed


def message(data):
    a, b, c, _, e = data
    return e ^ (1-(b if a else c))


def stream(x, site, count):
    """The 32 contact settings in parallel above the actual driving prefix."""
    mask = (1 << site)-1
    x &= mask
    a, b, c, d, e = 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000
    for _ in range(count):
        yield a, b, c, d, e
        p, q = M*(x >> (site-1)), M*(x >> (site-2) & 1)
        a, b, c, d, e = a ^ (p | q), b ^ (a | p), c ^ (a | b), d ^ (b | c), e ^ (c | d)
        x = push(x) & mask


@dataclass(frozen=True)
class Dates:
    load: int
    write: int
    result: int
    before: int
    after: int
    toggle: int
    sign_a: int
    sign_c: int
    bias: int
    swap: int


def routes(rows):
    """Find DE changes controlled by a function of just the first three bits."""
    lookup = defaultdict(list)
    out = defaultdict(list)
    for t, (_, _, _, d, e) in enumerate(rows):
        for j, old in lookup[d ^ e ^ M]:
            val = d ^ old
            if (val & 255)*0x01010101 == val:
                out[val].append((j, t, 0))
                out[val ^ M].append((j, t, 1))
        lookup[d ^ e].append((t, d))
    return out


@lru_cache(32)
def plans(code):
    """Recover the dates from literal prefix runs for both command values."""
    if not 0 <= code < 32:
        raise ValueError("Invalid arrival class")
    site = next(j for j in range(FIRST, FIRST+32) if arrival(j, 0) == code)
    h = (site-470)//2
    rows, alt = (list(stream(direct(packet((0, 0, 0, 0, q)), site, h), site, 2129))
                 for q in (0, 1))
    loads = {}
    writes = defaultdict(list)
    results = defaultdict(list)
    for t, (a, b, c, _, _) in enumerate(rows):
        low = a, b, c
        if low == alt[t][:3]:
            loads.setdefault(low, t)
        if (a, b ^ M, c) == alt[t][:3]:
            writes[low].append(t)
        if c ^ M == alt[t][2]:
            results[low].append(t)
    pairs = routes(rows)

    def options(mode):
        mu = twice(mode)
        for v, l in loads.items():
            a, b, c = v
            aa, bb, cc = low_action(mode, v)
            if aa != a ^ M or (not mu and not (cc ^ c) & 1):
                continue
            flip = int(bb != b)
            if bb != b ^ (M*flip):
                continue
            bias = (cc ^ c ^ bb ^ (a*(mu ^ flip))) & 1
            if cc != c ^ bb ^ (a*(mu ^ flip)) ^ (M*bias):
                continue
            pair = next((r for r in pairs[c] if r[0] > l), None)
            if pair is None:
                continue
            j, t, swap = pair
            for g, s in product(range(2), repeat=2):
                w = next((k for k in writes[aa ^ M*s, bb, c ^ M*g] if k > l), None)
                if w is None:
                    continue
                for i in results[aa, bb, cc]:
                    if i > w:
                        priority = (1-g, 1-s, int(alt[i][:2] == (aa, bb ^ M)),
                                    (cc ^ c) & 1, -max(t, i), l, w, i, j, t, swap, flip, bias)
                        yield priority, Dates(l, w, i, j, t, flip, s, g, bias, swap)

    return tuple(max(options(m), key=lambda z: z[0])[1] for m in range(16))


def arrival(site, q):
    return 16*((site-469) % 2) + ((site-470)//2+8*q) % 16


@dataclass(frozen=True)
class Station:
    data: tuple
    site: int
    mode: int
    dates: Dates
    period: int = 0

    @property
    def flight(self):
        return 0 if self.period else (self.site-470)//2

    @property
    def times(self):
        p = self.dates
        return tuple(26+self.flight+t for t in (p.load, p.write, p.result, p.before, p.after))

    def cells(self, x):
        return bits(x >> self.site, 5)

    def request(self, first, second):
        p = self.dates
        return 0, first ^ second ^ p.toggle ^ p.bias, first ^ p.swap

    def install(self, values=None):
        """Optionally program all five receiver bits using triangularity."""
        x = initial(self.data)
        if values is not None:
            validate(values)
            for j, value in enumerate(values, self.site):
                t = self.times[0 if j < self.site+3 else 3]
                if (direct(x, j+1, t) >> j) != value:
                    x ^= 1 << j
        return x

    def run(self, x, t):
        return direct(x, self.site+5, t)


def far(data, extra, mode):
    validate(data)
    if extra < 0 or not 0 <= mode < 16:
        raise ValueError("Use nonnegative extra distance and four mode bits")
    site = FIRST+extra
    return Station(data, site, mode, plans(arrival(site, message(data)))[mode])


def short(which=0):
    """Two independently searched finite-distance schedules."""
    if which == 0:
        return Station(bits(8, 5), 71, 14, Dates(0, 3532, 4994, 148, 228, 0, 1, 1, 1, 0), 32768)
    if which == 1:
        return Station(bits(18, 5), 73, 3, Dates(543, 1557, 2271, 924, 1320, 1, 0, 1, 1, 0), 32768)
    raise ValueError("Use short example 0 or 1")


@dataclass(frozen=True)
class Visit:
    start: tuple
    first: tuple
    send: tuple
    load: tuple
    write: tuple
    result: tuple
    before: tuple
    after: tuple

    @property
    def choice(self):
        return self.before[3] ^ self.after[3]

    def verify(self, s):
        a, b, c, d, e = s.data
        if self.start[:3] != (a, b, c) or self.first != (1-a, *toggle((b, c), a), d, e):
            raise AssertionError(("source", s, self))
        x = self.first[2-a]
        if self.send[3:] != toggle((d, e), 1-x) or self.send[4] != message(s.data):
            raise AssertionError(("command", s, self))
        p = s.dates
        a, b, c = self.load[:3]
        change = self.write[1] ^ ((twice(s.mode) ^ p.toggle) & a) ^ p.bias
        if (self.write[:3] != (1 ^ a ^ p.sign_a, b ^ p.toggle, c ^ p.sign_c) or
                self.result[:3] != (1-a, self.write[1], c ^ change) or
                self.after[3:] != toggle(self.before[3:], c ^ p.swap)):
            raise AssertionError(("receiver", s, self))


def operation(x, s, compare=True):
    """Replay the passage directly. All edits are separate runs."""
    times = (0, 6, 26)+s.times
    samples = {}
    now = 0
    for t in sorted(set(times)):
        x = s.run(x, t-now)
        samples[t] = x
        now = t
    v = Visit(*(bits(samples[t] >> 64, 5) for t in times[:3]),
              *(s.cells(samples[t]) for t in s.times))
    v.verify(s)
    if compare:
        l, w, r = s.times[:3]
        for i in (67, 68):
            z = samples[26] ^ (1 << i)
            u, a, b = (s.cells(s.run(z, t-26)) for t in (l, w, r))
            if (u[:3] != v.load[:3] or a[:3] != (v.write[0], v.write[1] ^ (i == 68), v.write[2])
                    or b[2] != v.result[2] ^ (i == 68) or (i == 67 and b[:3] != v.result[:3])):
                raise AssertionError(("source edit", i, v))
        z = samples[w] ^ (1 << (s.site+1))
        if s.cells(s.run(z, r-w))[2] == v.result[2]:
            raise AssertionError(("receiver edit", s, v))
    return v


def visits(s, values=None, count=5):
    if count < 1 or (count > 1 and not s.period):
        raise ValueError("Use one visit for long replay, a positive count for short examples")
    x = s.install(values)
    out = []
    for k in range(count):
        v = operation(x, s)
        if k and v.load[:3] != out[-1].result[:3]:
            raise AssertionError(("reload", out[-1], v))
        if not k and values is not None and v.load[:3]+v.before[3:] != values:
            raise AssertionError(("compiler", s, values, v))
        out.append(v)
        if k+1 < count:
            x = s.run(x, s.period)
    return tuple(out)


def check_native(x, s, v):
    """Independent physical windows including the one-site comparisons."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    row = Row(bin(x)[2:], 1-x.bit_length())

    def read(events, edit=None):
        flip = (edit[0], edit[0]-edit[1]) if edit else None
        order = sorted(set(events))
        name, raw = sample(row, [(t, t-site-4, 5) for t, site in order], flip=flip)
        lookup = dict(zip(order, raw))
        return name, tuple(bits(int(lookup[key], 2), 5) for key in events)

    events = [(t, 64) for t in (0, 6, 26)]+[(t, s.site) for t in s.times]
    name, actual = read(events)
    if v != Visit(*actual):
        raise AssertionError(("native", v, actual))
    l, w, r, j, t = s.times
    for i in (67, 68):
        _, (a, b, c) = read(events[3:6], (26, i))
        if (a[:3] != v.load[:3] or b[:3] != (v.write[0], v.write[1] ^ (i == 68), v.write[2])
                or c[2] != v.result[2] ^ (i == 68) or (i == 67 and c[:3] != v.result[:3])):
            raise AssertionError(("native command", i, a, b, c))
    _, (new,) = read([(r, s.site)], (w, s.site+1))
    if new[2] == v.result[2]:
        raise AssertionError(("native B", new))
    if s.period:
        for edit in (None, (w, s.site+1), (r, s.site+2)):
            _, (a, b, c) = read([(s.period+u, s.site) for u in (l, j, t)], edit)
            if a[2] != v.result[2] ^ bool(edit) or c[3:] != toggle(b[3:], a[2] ^ s.dates.swap):
                raise AssertionError(("native reload", edit, a, b, c))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--short", type=int, choices=(0, 1), default=0)
    parser.add_argument("--far", type=int, metavar="EXTRA")
    parser.add_argument("--mode", type=int, choices=range(16), default=0)
    parser.add_argument("--source", default="00010", help="home ABC at zero and DE at six, long replay")
    parser.add_argument("--data", help="receiver ABC at load and DE before the toggle")
    parser.add_argument("--choices", help="override receiver ABC with two requested D/E destinations")
    parser.add_argument("--visits", type=int, default=5)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    for value in (args.data, args.source):
        if value is not None and (len(value) != 5 or set(value)-{"0", "1"}):
            parser.error("Supply five bits each")
    if args.visits < 1 or (args.far is not None and args.far < 0):
        parser.error("Use a positive count and a nonnegative extra distance")
    values = tuple(map(int, args.data)) if args.data is not None else None
    s = short(args.short) if args.far is None else far(tuple(map(int, args.source)), args.far, args.mode)
    if args.choices is not None:
        if len(args.choices) != 2 or set(args.choices)-{"D", "E"}:
            parser.error("Supply two destinations")
        values = s.request(*(int(t == "D") for t in args.choices))+(values or (0,)*5)[3:]
    rows = visits(s, values, args.visits if s.period else 1)
    v = rows[0]
    print(f"ABC at home {text(v.start[:3])}, BC at six {text(v.first[1:3])}, "
          f"DE {text(v.first[3:])}→{text(v.send[3:])}, command {v.send[4]}")
    print(f"First receiver ray {s.site}, mode {s.mode}, dates {s.times}")
    print(f"Direct period {s.period}" if s.period else "One local passage assuming the specified return mode")
    print("visit  load  write  result   DE    choice")
    for k, v in enumerate(rows):
        print(f"{k:5}  {text(v.load[:3])}    {text(v.write[:3])}    {text(v.result[:3])}   "
              f"{text(v.before[3:])}→{text(v.after[3:])}   {'ED'[v.choice]}")
    if args.native:
        print("Physical replay", check_native(s.install(values), s, rows[0]))


if __name__ == "__main__":
    main()
