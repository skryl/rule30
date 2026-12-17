"""Run a freshly written command across a long blank interval in Rule 30.

Ray j occupies site t-j at tick t. The compiler sets four initial data
bits per link. An eight-tick preimage puts an actual controller write
before launch, so this entire finite demonstration can be run directly.
The growing epoch theorem is in Rule30/ForwardReach.lean.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward.wall.forward_wall import read
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, pack, passes
from research.general.rule30.rule30 import Row


# Index = parity of the gap times 16, plus flight time modulo 16.
# Load, write, relay, A at d+1, D at d+3. Dates are relative to arrival.
PLANS = (
    (3, 391, 655, 1, 0), (9, 491, 1311, 0, 0), (3, 299, 1099, 1, 1),
    (1, 700, 1654, 1, 1), (9, 1840, 1938, 1, 0), (3, 213, 1567, 0, 1),
    (9, 90, 298, 1, 1), (3, 1578, 1624, 0, 1), (0, 351, 997, 0, 0),
    (2, 652, 712, 1, 1), (23, 702, 1234, 0, 0), (1, 441, 535, 1, 1),
    (11, 631, 879, 0, 0), (2, 471, 1177, 1, 0), (8, 984, 1926, 0, 1),
    (34, 132, 1282, 0, 0), (0, 382, 490, 0, 0), (72, 1123, 1565, 0, 0),
    (2, 801, 1735, 1, 1), (1, 28, 116, 0, 0), (0, 599, 1423, 1, 0),
    (0, 1717, 2129, 1, 0), (11, 787, 2019, 0, 1), (1, 28, 116, 1, 0),
    (3, 1182, 1672, 1, 1), (39, 842, 974, 1, 1), (12, 1461, 1649, 1, 0),
    (1, 28, 116, 0, 0), (7, 1071, 1447, 0, 0), (39, 383, 1423, 0, 1),
    (102, 549, 1475, 1, 1), (1, 28, 116, 1, 0),
)


@dataclass(frozen=True)
class Request:
    q: int
    a: int
    b: int
    c: int
    d: int
    extra: int = 0

    def __post_init__(self):
        if any(v not in (0, 1) for v in (self.q, self.a, self.b, self.c, self.d)):
            raise ValueError("Supply five bits")
        if self.extra < 0:
            raise ValueError("The extra distance must be nonnegative")

    @classmethod
    def parse(cls, word):
        if len(word) != 5 or set(word) - {"0", "1"}:
            raise ValueError("Supply five bits in Q, A, B, C, D order")
        return cls(*map(int, word))

    @property
    def first(self):
        return self.a, self.b

    @property
    def second(self):
        return self.c, self.d


def toggle(pair, q):
    a, b = pair
    return a ^ q, b ^ (1-q)


@dataclass(frozen=True)
class Link:
    front: int
    marker: int

    def __post_init__(self):
        if self.front < 29 or self.marker-self.front < 12802:
            raise ValueError("Allow at least 29 rays behind the front and a gap of at least 12802")

    @property
    def tap(self):
        return self.front-29

    @property
    def flight(self):
        return (self.marker-self.front-1)//2

    @property
    def code(self):
        return (self.marker-self.front) % 2 * 16 + self.flight % 16

    @property
    def dates(self):
        return tuple(self.flight+t for t in PLANS[self.code][:3])

    @property
    def offsets(self):
        direct_order, swap = PLANS[self.code][3:]
        return 2-direct_order, 1+direct_order, 3+swap, 4-swap

    def site(self, q):
        return self.marker + self.offsets[1-q]

    def records(self, x):
        return tuple((x >> (self.marker+i)) & 1 for i in self.offsets)

    def raw(self, first, second):
        return sum(b << (i-1) for b, i in zip(first+second, self.offsets))


@dataclass(frozen=True)
class Result:
    q: int
    loaded: tuple
    written: tuple
    second: tuple
    relayed: tuple

    @property
    def selected(self):
        return self.written[1-self.q]


def program(y, q):
    """Controller output bits Y and Z and a finite transmitting front."""
    if y not in (0, 1) or q not in (0, 1):
        raise ValueError("Controller bits must be binary")
    w = 0x2182f1e713 | (y << 30) | (q << 29)
    return int(f"{w:038b}"[::-1], 2)


@lru_cache(None)
def header(q):
    """Generate the next 4260-cell front directly from a single 1."""
    if q not in (0, 1):
        raise ValueError("A header bit must be binary")
    t = 6400 + (1-q)*4
    x = direct(1, 2*t+1, t)
    return x >> (2*t+1-4260)


def install(x, link, request):
    """Triangular inverse on just the four initial data rays."""
    _, t, _ = link.dates
    goal = link.raw(toggle(request.first, request.q), request.second)
    for j in range(4):
        i = link.marker+1+j
        if ((direct(x, i+1, t) >> i) ^ (goal >> j)) & 1:
            x ^= 1 << i
    return x


def compile_bank(y, requests, end=1):
    """The finite row at launch and the address of every prepared link."""
    x = program(y, requests[0].q if requests else end)
    front = 37
    links = []
    for i, r in enumerate(requests):
        link = Link(front, front+12802+r.extra)
        nxt = requests[i+1].q if i+1 < len(requests) else end
        x |= (1 << link.marker) | (header(nxt) << (link.marker+5))
        x = install(x, link, r)
        links.append(link)
        front = link.marker+4264
    return x, tuple(links)


def advance(x, link, compare=True):
    """Direct forward run. Single-cell comparisons start in separate rows."""
    l, w, k = link.dates
    width = link.marker+5
    q = (x >> link.tap) & 1
    loaded = direct(x, width, l)
    written = direct(loaded, width, w-l)
    relayed = direct(written, width, k-w)
    a = link.records(loaded)[:2]
    b = link.records(written)
    c = link.records(relayed)[2:]
    result = Result(q, a, b[:2], b[2:], c)
    if result.written != toggle(a, q) or c != toggle(result.second, result.selected):
        raise AssertionError(("passage", link, result))
    if compare:
        other = advance(x ^ (1 << link.tap), link, False)
        if other.loaded != a or other.written != toggle(a, 1-q):
            raise AssertionError(("command", link, result, other))
        for s in (0, 1):
            alt = direct(written ^ (1 << link.site(s)), width, k-w)
            want = tuple(bit ^ (q == s) for bit in c)
            if link.records(alt)[2:] != want:
                raise AssertionError(("comparison", link, s, c))
    return result


def before_launch(x):
    """Compile an eight-tick prelude for a finite direct demonstration."""
    n = x.bit_length()
    seed = pack(passes(bits(x, n), 8))
    before, after = read(seed, 1), read(x, 1)
    if before.address != 1 or before.next() != after or direct(seed, n, 8) != x:
        raise AssertionError("Invalid controller prelude")
    return seed


def check_native(seed, link, result):
    """Independent physical-site replay, including all three single edits."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    row = Row(bin(seed)[2:], 1-seed.bit_length())
    l, w, k = (8+t for t in link.dates)
    queries = [(t, t-link.marker-4, 4) for t in (l, w, k)]
    name, windows = sample(row, [(0, -8, 2), (2, 2-6, 1), (8, 8-8, 2)] + queries)
    old, control, new = windows[:3]
    if control != "0" or old[1] != new[1] or old[0] == new[0]:
        raise AssertionError(("controller", old, control, new))

    def decode(s):
        return link.records(int(s, 2) << (link.marker+1))

    a, b, c = map(decode, windows[3:])
    if (a[:2], b, c[2:]) != (result.loaded, result.written+result.second, result.relayed):
        raise AssertionError(("native", name, windows, result))
    _, alt = sample(row, queries[:2], flip=(8, 8-link.tap))
    u, v = map(decode, alt)
    if u[:2] != a[:2] or v[:2] != toggle(a[:2], 1-result.q):
        raise AssertionError(("native command", windows, alt))
    for bit in (0, 1):
        _, alt = sample(row, queries[-1:], flip=(w, w-link.site(bit)))
        if decode(alt[0])[2:] != tuple(b ^ (bit == result.q) for b in c[2:]):
            raise AssertionError(("native read", bit, c, alt))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests", nargs="*", type=Request.parse, metavar="QABCD")
    parser.add_argument("--y", type=int, choices=(0, 1), default=1)
    parser.add_argument("--end", type=int, choices=(0, 1), default=1)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.extra < 0:
        parser.error("Use a nonnegative extra distance")
    requests = args.requests or [Request.parse("10110")]
    requests = [Request(r.q, r.a, r.b, r.c, r.d, args.extra) for r in requests]
    x, links = compile_bank(args.y, requests, args.end)
    seed = before_launch(x)
    before, after = read(seed, 1), read(x, 1)
    print(f"Ticks 0 to 8   YZ {before.y}{before.z} -> {after.y}{after.z}")
    for req, link in zip(requests, links):
        result = advance(x, link)
        if result.loaded != req.first or result.second != req.second:
            raise AssertionError(("preparation", req, result))
        print(f"Command ray {link.tap}   marker {link.marker}   ABCD rays "
              f"{tuple(link.marker+i for i in link.offsets)}")
        a, b, c = (t+8 for t in link.dates)
        print(f"  Ticks {a} to {b}   Q={req.q}   AB {result.loaded} -> {result.written}")
        print(f"  Ticks {b} to {c}   selected={result.selected}   "
              f"CD {result.second} -> {result.relayed}")
        if args.native:
            print("  Physical replay", check_native(seed, link, result))


if __name__ == "__main__":
    main()
