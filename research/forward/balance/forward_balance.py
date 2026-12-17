"""Trace a programmable three-bit register on an ordinary Rule 30 orbit.

Short periods are run in full. At long distances this replays the local
operation for a specified contact mode. Finding the actual mode there
would require a much longer run. The Lean proof covers all 16 modes.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward.carry.forward_carry import address
from research.forward.reach.forward_reach import program
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, pack, push, text
from research.general.rule30.rule30 import Row


def mode_step(u, v):
    """One period on a packed ABC at contact, A in the low bit."""
    flip, carry, control, offset = bits(u, 4)
    a, b, c = bits(v, 3)
    return pack((1-a, b ^ flip, c ^ offset ^ (a & carry) ^ (b & control)))


def twice(u):
    flip, carry, control, _ = bits(u, 4)
    return carry ^ (flip & control)


@lru_cache(None)
def remap(u, mask):
    # A truth table whose input is the triple after one period.
    return pack(mask >> mode_step(u, i) & 1 for i in range(8))


def balance(data, carry):
    a, b, c = data
    return 1-a, b, c ^ (1-b) ^ (a & carry)


def gate(data):
    a, b, c = data
    return a, b, c ^ (a & (1-b))


@dataclass(frozen=True)
class Station:
    y: int
    site: int
    mode: int
    load: int
    write: int
    test: int
    finish: int

    def __post_init__(self):
        if (self.site < 39 or self.y not in (0, 1) or not 0 <= self.mode < 16 or
                not self.flight <= self.load < self.write < self.test < self.finish):
            raise ValueError("Invalid balance station")

    @property
    def flight(self):
        return (self.site-39)//2

    @property
    def carry(self):
        return twice(self.mode)

    def triple(self, x):
        return bits(x >> self.site, 3)

    def run(self, x, t):
        return direct(x, self.site+4, t)

    def install(self, data):
        """Set a desired triple at first load by adjusting the initial patch."""
        if len(data) != 3 or any(b not in (0, 1) for b in data):
            raise ValueError("Expected three bits in ABC order")
        x = program(self.y, 1)
        for i, value in enumerate(data):
            j = self.site+i
            x |= (value ^ (direct(x, j+1, self.load) >> j)) << j
        return x

    def operands(self):
        """Compute the early operand date and fixed XOR offset."""
        x = program(self.y, 1)
        bias = self.triple(self.run(x, self.load))[1]
        other = self.triple(self.run(x | (1 << self.site), self.load))[1]
        early = int(bias == other)
        # In short examples A itself may have toggled at tick 1.
        a, b, _ = self.triple(self.run(x, early))
        return early, bias ^ a ^ b


def truth(x, site):
    """Eight raw inputs above a directly stepped driving prefix."""
    a, b, c = 0xaa, 0xcc, 0xf0
    mask = (1 << site)-1
    while True:
        yield a, b, c
        d = 255 if x >> (site-1) & 1 else 0
        e = 255 if x >> (site-2) & 1 else 0
        a, b, c = a ^ (d | e), b ^ (d | a), c ^ (a | b)
        x = push(x) & mask


@lru_cache(2)
def signals(y, site, bound):
    flight = (site-39)//2
    waves = []
    for q in (1, 0):
        wave = truth(direct(program(y, q), site, flight), site)
        waves.append([next(wave) for _ in range(bound+1)])
    return tuple(zip(*waves))


def search(y, site, mode, bound=1539):
    """Derive the four dates independently of the Lean table."""
    if site < 39 or not 0 <= mode < 16:
        raise ValueError("Supply a site of at least 39 and a four-bit mode")
    starts, writes, tests = {}, {}, {}
    mu = twice(mode)
    for t, (x, other) in enumerate(signals(y, site, bound), (site-39)//2):
        a, b, c = x
        if x in tests:
            return Station(y, site, mode, *tests[x], t)
        for load, write, finish in writes.get(x, ()):
            tests.setdefault(finish, (load, write, t))
        key = (a ^ 255, b, c, other[0], other[1] ^ 255)
        if key in starts:
            load, finish = starts[key]
            test = (a, b, c ^ (a & (b ^ 255)))
            writes.setdefault(test, []).append((load, t, finish))
        if t >= 2 and x[:2] == other[:2] and remap(mode, b) == b:
            end = c ^ (b ^ 255) ^ (a * mu)
            if remap(mode, c) == end:
                starts.setdefault(x+other[:2], (t, (a ^ 255, b, end)))
    raise ValueError("No common schedule in this window")


def far(y, extra, mode):
    if extra < 0:
        raise ValueError("Supply a nonnegative extra distance")
    return search(y, 12840+extra, mode)


def short(y, exponent):
    """Look for a free second site. Recover the mode on the actual prefix."""
    site = address(y, exponent)
    high = address(y, exponent+1)
    if high == site+1:
        site = high
        exponent += 1
        high = address(y, exponent+1)
    period = 1 << exponent
    contact = direct(program(y, 1), site, (site-39)//2)
    r, s, t = (direct(contact | (v << site), site+3, period) >> site for v in range(3))
    mode = pack((r >> 1 & 1, (s ^ r) >> 2, (t ^ r) >> 2, r >> 2))
    if (high < site+2 or twice(mode) != int(high == site+2) or
            [mode_step(mode, i) for i in range(3)] != [r, s, t]):
        raise AssertionError(("mode", site, high, mode, r, s, t))
    return exponent, search(y, site, mode, 4096)


@dataclass(frozen=True)
class Visit:
    early: tuple
    load: tuple
    write: tuple
    test: tuple
    response: int
    finish: tuple


def operation(x, s, compare=True):
    """Observe one operation. All changes below use separate diagnostic copies."""
    early, bias = s.operands()
    a, b = s.triple(s.run(x, early))[:2]
    l = s.run(x, s.load)
    w = s.run(l, s.write-s.load)
    t = s.run(w, s.test-s.write)
    d = s.run(t, s.finish-s.test)
    load, write, test, finish = map(s.triple, (l, w, t, d))
    response = (push(t) ^ t) >> (s.site+3) & 1
    if (load[1] != a ^ b ^ bias or write != (1-load[0], *load[1:]) or
            test != gate(write) or response != test[1] | test[2] or
            finish != balance(load, s.carry)):
        raise AssertionError(("operation", s, load, write, test, finish))
    if compare:
        off = s.run(x ^ (1 << 8), s.load)
        lower = s.triple(off)[:2]
        changed = s.triple(s.run(off, s.write-s.load))[:2]
        if lower != load[:2] or changed != (load[0], 1-load[1]):
            raise AssertionError(("command", s))
        for j in (0, 1):
            u = w ^ (1 << (s.site+j))
            if s.triple(s.run(u, s.test-s.write)) != gate(s.triple(u)):
                raise AssertionError(("gate", s, j))
        alt = push(t ^ (1 << (s.site+2)))
        if ((alt ^ push(t)) >> (s.site+3) & 1) != 1-test[1]:
            raise AssertionError(("response", s))
    return Visit((a, b), load, write, test, response, finish)


def visits(s, exponent, data, count):
    if count < 1 or exponent < 18 or s.finish >= 1 << exponent:
        raise ValueError("Use positive visits and a suitable short exponent")
    x = s.install(data)
    records = []
    for k in range(count):
        u = operation(x, s)
        if u.load != (records[-1].finish if k else data):
            raise AssertionError(("reload", k, s))
        if k and u.early != tuple(1-b for b in records[-1].early):
            raise AssertionError(("operands", k, s))
        records.append(u)
        if k+1 < count:
            x = s.run(x, 1 << exponent)
    return tuple(records)


def check_native(x, s, result):
    """Trace a local visit at physical sites t-j with orbit_fast."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    row = Row(bin(x)[2:], 1-x.bit_length())
    times = (s.load, s.write, s.test, s.test+1, s.finish)
    queries = [(t, t-s.site-3, 4) for t in times]
    name, windows = sample(row, queries)
    values = [bits(int(w, 2), 4) for w in windows]
    if (tuple(values[i][:3] for i in (0, 1, 2, 4)) !=
            (result.load, result.write, result.test, result.finish) or
            values[2][3] ^ values[3][3] != result.response):
        raise AssertionError(("native", name, result, values))
    _, off = sample(row, queries[:2], flip=(0, -8))
    if [bits(int(w, 2), 2) for w in off] != [
            result.load[:2], (result.load[0], 1-result.load[1])]:
        raise AssertionError(("native command", off))
    for j in (0, 1):
        _, v = sample(row, queries[2:3], flip=(s.write, s.write-s.site-j))
        if bits(int(v[0], 2), 3) != gate(bits(pack(result.write) ^ (1 << j), 3)):
            raise AssertionError(("native gate", j, v))
    _, v = sample(row, queries[3:4], flip=(s.test, s.test-s.site-2))
    if (int(v[0], 2) >> 3) ^ values[3][3] != 1-result.test[1]:
        raise AssertionError(("native response", v))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--y", choices=(0, 1), type=int, default=1)
    parser.add_argument("--exponent", type=int, default=18)
    parser.add_argument("--visits", type=int, default=5)
    parser.add_argument("--far", metavar="EXTRA", type=int)
    parser.add_argument("--mode", choices=range(16), type=int, default=0)
    parser.add_argument("--data", default="010", help="ABC at the first load")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if len(args.data) != 3 or set(args.data) - {"0", "1"}:
        parser.error("Supply three bits in ABC order")
    data = tuple(map(int, args.data))
    if args.far is None:
        if args.visits < 1 or args.exponent < 18:
            parser.error("Use positive visits and an exponent of at least 18")
        e, s = short(args.y, args.exponent)
        rows = visits(s, e, data, args.visits)
        print(f"Direct short run, period 2^{e}")
    else:
        if args.far < 0:
            parser.error("Use a nonnegative extra distance")
        s = far(args.y, args.far, args.mode)
        rows = [operation(s.install(data), s)]
        print("Long-distance local replay for one specified mode")
    print(s)
    print("visit   early   load   write   test   D change   finish   A+2C")
    for k, v in enumerate(rows):
        print(f"{k:5}    {text(v.early)}    {text(v.load)}    {text(v.write)}    "
              f"{text(v.test)}       {v.response}        {text(v.finish)}       "
              f"{v.finish[0]+2*v.finish[2]}")
    if args.native:
        print("First operation", check_native(s.install(data), s, rows[0]))


if __name__ == "__main__":
    main()
