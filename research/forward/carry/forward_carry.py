"""Direct recurring Rule 30 writes, persistent data and a carry to the next level.

Small powers use a separately searched schedule for each short distance.
The uniform Lean proof uses the long-distance schedules in PLANS and
every exponent from 12840 on. No long-clock jump is simulated here.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward.reach.forward_reach import program, toggle
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import direct, push
from research.general.rule30.rule30 import Row


# Primary write, controlled write, reverse C and D. Offsets from load.
PLANS = (
    (209, 555, 0), (377, 703, 1), (195, 827, 1), (549, 897, 1),
    (155, 471, 0), (457, 1329, 0), (144, 702, 0), (968, 1040, 0),
    (217, 315, 1), (40, 794, 0), (277, 339, 1), (159, 367, 1),
    (155, 229, 0), (811, 1077, 0), (251, 397, 0), (225, 459, 1),
    (61, 409, 0), (259, 455, 1), (1279, 1675, 0), (480, 712, 0),
    (943, 1363, 0), (26, 698, 0), (566, 1292, 0), (675, 753, 1),
    (218, 244, 0), (292, 1112, 0), (110, 590, 1), (598, 760, 1),
    (359, 439, 0), (26, 380, 1), (857, 1257, 0), (869, 1105, 1),
)


@dataclass(frozen=True)
class Gate:
    site: int
    load: int
    write: int
    use: int
    swap: int

    def __post_init__(self):
        if (self.site < 39 or self.load != (self.site-39)//2 or
                not self.load < self.write < self.use or self.swap not in (0, 1)):
            raise ValueError("Invalid gate geometry")

    def cells(self, x):
        a, b, c, d = ((x >> (self.site+i)) & 1 for i in range(4))
        return (a, b, d, c) if self.swap else (a, b, c, d)

    def step(self, x, t):
        return direct(x, self.site+4, t)


def far(extra=0):
    if extra < 0:
        raise ValueError("The extra distance must be nonnegative")
    s = 12840 + extra
    load = (s-39)//2
    write, use, swap = PLANS[((s-38) % 2)*16 + load % 16]
    return Gate(s, load, load+write, load+use, swap)


def address(y, exponent):
    """Find the first changed ray on a short actual orbit."""
    if exponent < 18:
        raise ValueError("Start the small examples at exponent 18")
    w = 96
    seed = program(y, 1)
    while True:
        changes = direct(seed, w, 1 << exponent) ^ seed
        if changes:
            return (changes & -changes).bit_length()-1
        w *= 2


def truth(seed, site):
    """Four truth tables in parallel above a directly stepped prefix."""
    mask = (1 << site)-1
    a, b, c, d = 0xAAAA, 0xCCCC, 0xF0F0, 0xFF00
    while True:
        yield a, b, c, d
        p = 0xFFFF if seed >> (site-1) & 1 else 0
        q = 0xFFFF if seed >> (site-2) & 1 else 0
        a, b, c, d = a ^ (p | q), b ^ (a | p), c ^ (a | b), d ^ (b | c)
        seed = push(seed) & mask


def search(y, site, bound=4096):
    """Find dates for one short distance, fixing all sixteen inputs together."""
    if site < 39:
        raise ValueError("The free records must follow at least one zero")
    load = (site-39)//2
    x, z = truth(program(y, 1), site), truth(program(y, 0), site)
    targets = {}
    for t in range(load+bound+1):
        a, b = next(x), next(z)
        if t <= load:
            initial = a[:2]
            continue
        if a in targets:
            w, swap = targets[a]
            return Gate(site, load, w, t, swap)
        u, v = initial
        if a[:2] != (u ^ 65535, v) or b[:2] != (u, v ^ 65535):
            continue
        for swap in (0, 1):
            bit = a[0] ^ (65535*swap)
            end = a[0], a[1], a[2] ^ bit, a[3] ^ bit ^ 65535
            targets.setdefault(end, (t, swap))
    raise ValueError("No common schedule in this search window")


@dataclass(frozen=True)
class Visit:
    load: tuple
    write: tuple
    use: tuple
    high: int

    @property
    def report(self):
        return self.write[3] ^ self.use[3]


def operation(x, g, high=0, compare=True):
    """Measure one complete two-stage operation and diagnostic copies."""
    a = g.step(x, g.load)
    b = g.step(a, g.write-g.load)
    c = g.step(b, g.use-g.write)
    u, v, w = g.cells(a), g.cells(b), g.cells(c)
    if v[:2] != toggle(u[:2], 1) or w != v[:2]+toggle(v[2:], v[0]):
        raise AssertionError(("operation", g, u, v, w))
    if compare:
        z = g.step(x ^ (1 << 8), g.load)
        if g.cells(z) != u or g.cells(g.step(z, g.write-g.load))[:2] != toggle(u[:2], 0):
            raise AssertionError(("command", g))
        for offset in (0, 1):
            changed = g.step(b ^ (1 << (g.site+offset)), g.use-g.write)
            if g.cells(changed)[2:] != toggle(v[2:], v[0] ^ (1-offset)):
                raise AssertionError(("relay", g, offset))
    return Visit(u, v, w, direct(x, high+1, g.write) >> high & 1)


def visits(y, exponent, count):
    if count < 1:
        raise ValueError("Expected at least one visit")
    seed = program(y, 1)
    g = search(y, address(y, exponent))
    high = address(y, exponent+1)
    width = max(g.site+4, high+1)
    x = seed
    records = []
    mask = None
    for k in range(count):
        if x & ((1 << g.site)-1) != seed:
            raise AssertionError(("return", k, g.site))
        v = operation(x, g, high)
        if v.load[0] != k % 2 or v.report != k % 2:
            raise AssertionError(("phase", k, v))
        if k:
            prev = records[-1]
            m = v.high ^ prev.high ^ prev.write[0]
            if prev.write[0] != v.load[0] or (mask is not None and m != mask):
                raise AssertionError(("carry", k, prev, v))
            mask = m
        records.append(v)
        if k+1 < count:
            x = direct(x, width, 1 << exponent)
    return g, high, mask, tuple(records)


def check_native(seed, g, result):
    """Replay a single local operation in physical coordinates."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    row = Row(bin(seed)[2:], 1-seed.bit_length())
    queries = [(t, t-g.site-3, 4) for t in (g.load, g.write, g.use)]
    name, windows = sample(row, queries)

    def decode(w):
        return g.cells(int(w, 2) << g.site)

    if tuple(map(decode, windows)) != (result.load, result.write, result.use):
        raise AssertionError(("native", name, result, windows))
    _, changed = sample(row, queries[1:2], flip=(0, -8))
    if decode(changed[0])[:2] != toggle(result.load[:2], 0):
        raise AssertionError(("native command", changed))
    for p in range(2):
        _, altered = sample(row, queries[2:], flip=(g.write, g.write-g.site-p))
        if decode(altered[0])[2:] != toggle(result.write[2:], result.write[0] ^ (1-p)):
            raise AssertionError(("native relay", p, altered))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--y", choices=(0, 1), type=int, default=1)
    parser.add_argument("--exponent", type=int, default=18)
    parser.add_argument("--visits", type=int, default=8)
    parser.add_argument("--far", metavar="EXTRA", type=int)
    parser.add_argument("--data", choices=range(16), type=int, default=0)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    seed = program(args.y, 1)
    if args.far is None:
        if args.visits < 1 or args.exponent < 18:
            parser.error("Use positive visits and a direct exponent of at least 18")
        g, high, mask, rows = visits(args.y, args.exponent, args.visits)
        print(f"Short direct schedule, period 2^{args.exponent}, high ray {high}, mask {mask}")
    else:
        if args.far < 0:
            parser.error("Use a nonnegative extra distance")
        g = far(args.far)
        seed |= args.data << g.site
        rows = [operation(seed, g)]
        print("Uniform long-distance schedule, one direct visit")
    print(g)
    print("visit    load    write    relay    report    high")
    for k, v in enumerate(rows):
        bits = ["".join(map(str, w)) for w in (v.load, v.write, v.use)]
        print(f"{k:5}    {bits[0]}    {bits[1]}     {bits[2]}     {v.report}         "
              f"{v.high if args.far is None else '-'}")
    if args.native:
        print("First operation", check_native(seed, g, rows[0]))


if __name__ == "__main__":
    main()
