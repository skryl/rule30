"""Check the two-rule (10,0) source, literal first writes and fixed alarm.

The physical clock and comparison are Balance. The interpreter, slot
queries and diagnostic edits are independent checks of its ordinary run.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, CLOCK, MARKER, cutoff, install
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Program, binary

TABLE = Program(("10", "0"))
WIDTH = 8280
PLATE = 8226
LOCATIONS = ((197, 198, 199, 203), (245, 249, 250, 253))


def complement(s):
    return binary(s).translate(str.maketrans("01", "10"))


def source(l, r):
    return "".join("1100" if x == "1" else "0000" for x in binary(l)) + \
           "".join("0110" if y == "1" else "0000" for y in binary(r))


def classify(l, r):
    n, m = binary(l).count("1"), binary(r).count("1")
    return n < m or 2*m <= n


def terminal(w, phase=0):
    """Run the actual program until empty or the exact recurring pair."""
    for i, (p, v) in enumerate(TABLE.states(w, 20*len(w)+50, phase)):
        if not v:
            return i, True
        if p == 0 and v == "1010":
            return i, False
    raise ArithmeticError("interpreter sample bound reached")


@dataclass(frozen=True)
class Plate:
    left: str
    right: str
    packets: str
    gap: int

    @property
    def source(self):
        return source(self.left, self.right)

    @property
    def through(self):
        return cutoff(len(self.packets), len(self.right))

    def build(self):
        return install(self.packets, len(self.right))


def layout(u, v):
    # All widths and the stripe are fixed before assigning payload bits.
    extra = "1"*(len(u)+1)
    l, r = binary(u)+extra, binary(v)+extra
    gap = (len(l)+len(r)+199)//200
    return Plate(l, r, "0"*gap+l+complement(r), gap)


@dataclass(frozen=True)
class Slot:
    index: int
    right: bool
    ray: int
    raw: int
    write: int
    read: int
    active: str
    address: int

    @property
    def digit(self):
        return 250 if self.right else 197

    def hit(self, t):
        return t, self.ray+self.digit+t

    def triple(self, t):
        return t, self.ray+(249 if self.right else 197)+t, 8


def slots(plan):
    """Predicted observation dates only. No calls to this from the installer."""
    t = 77+7140*plan.gap
    address = len(plan.source)
    for i, b in enumerate(plan.left+plan.right):
        right = i >= len(plan.left)
        j = i+plan.gap
        ray = 90+1140*len(plan.packets)-WIDTH*(j+1)
        yield Slot(i, right, ray, 34*i+(5 if right else 13), 34*i+(9 if right else 26),
                   t, b, address)
        address += 3*int(b)
        t += 7140+170*int(plan.packets[j])


def alarm(plan, row, *, flip=None, flips=()):
    return first(row, MARKER, plan.through, site=-12, flip=flip, flips=flips)[1]


def check_contacts(plan, row, *, all_seams=False):
    """Verify raw input, contiguous writes, FIFO return and actual tag addresses."""
    n = len(plan.source)
    states = list(TABLE.states(plan.source, n))
    generated = states[n][1]
    windows = []
    result = []
    def observe(window, expected):
        windows.append((*window, expected))

    for s in slots(plan):
        i = 4*s.index
        pointer = i+len(states[i][1])
        if pointer != s.address or i+3 >= n:
            raise AssertionError(("address", s, pointer))
        frame = plan.source[i:i+4]
        for j, b in zip(LOCATIONS[s.right], frame):
            observe((s.raw, s.ray+j+s.raw, 1), b)
        old = states[i][1][4:]
        data = states[i+4][1][len(old):]
        if states[i+4][1] != old+data or generated[pointer-n:pointer-n+len(data)] != data:
            raise AssertionError(("queue", s))
        if bool(data) != (s.active == "1"):
            raise AssertionError(("validity", s))
        result.append(data)
        for t in (s.write, s.read):
            _, x, _ = s.triple(t)
            observe((t, x, 3), data or "000")
            observe((t, x+(4 if s.right else 7), 1), s.active)
        seam = s.ray+WIDTH
        begin = 0 if all_seams else s.read-9
        for t in range(begin, s.read+1):
            observed = (CLOCK[t % 17] & 1) ^ int(t == s.read)
            observe((t, seam+t, 1), str(observed))
        if not s.raw < s.write < 34*(s.index+1) <= 34*(n//4) < s.read:
            raise AssertionError(("order", s))
    if "".join(result) != generated:
        raise AssertionError("the writes do not reconstruct the generated word")
    windows.sort()
    name, got = sample(row, [(t, x, w) for t, x, w, _ in windows])
    for actual, window in zip(got, windows):
        if actual != window[-1]:
            raise AssertionError((window, actual))
    return name, generated


def check_pin(row, s):
    for t in (s.raw, s.write):
        points = [s.read] if t == s.write else [s.write, s.read]
        _, got = sample(row, [s.triple(p) for p in points], flip=s.hit(t))
        for data in got:
            if data[int(s.right)] == s.active or data[4 if s.right else 7] != s.active:
                raise AssertionError(("pin", s, t, data))


@lru_cache(maxsize=2)
def replacement(bit):
    z = int(BLOCKS[bit][::-1], 2)
    for _ in range(9):
        z ^= (z >> 1) | (z >> 2)
    return f"{z:08280b}"[::-1][:PLATE]


def exchange(plan, s):
    """All differences between the two live plates at clock phase nine."""
    j = s.index+plan.gap
    edited = plan.packets[:j]+complement(plan.packets[j])+plan.packets[j+1:]
    new = install(edited, len(plan.right))
    changes = [(s.read, s.ray+s.read+i) for i, (a, b) in
               enumerate(zip(replacement(0), replacement(1))) if a != b]
    expected = first(new, MARKER, plan.through, site=-12)[1]
    actual = alarm(plan, plan.build(), flips=changes)
    if actual != expected:
        raise AssertionError(("plate replacement", expected, actual))
    return actual


@dataclass(frozen=True)
class Run:
    source: str
    generated: str
    terminal: int
    halts: bool
    first_hit: int | None
    cutoff: int
    backend: str


def replay(u, v, *, all_seams=False):
    plan = layout(u, v)
    row = plan.build()
    name, generated = check_contacts(plan, row, all_seams=all_seams)
    ticks, halts = terminal(plan.source)
    if halts != classify(plan.left, plan.right) or halts != (u.count("1") < v.count("1")):
        raise AssertionError("source disagreement")
    found = alarm(plan, row)
    predicted = 1224+7140*len(plan.packets)+1326*plan.packets.count("1") if halts else None
    if found != predicted:
        raise AssertionError(("alarm", found, predicted))
    return Run(plan.source, generated, ticks, halts, found, plan.through, name)


@dataclass(frozen=True)
class Cut:
    command: int
    slot: int
    edit: tuple[int, int]
    original_hit: int | None
    edited_hit: int
    certified_hit: int
    original_periodic: int
    edited_drains: int


def fault(u, v):
    """Only the generated cell is changed. Check the logical edit separately."""
    if u.count("1") != v.count("1") or u.count("1") < 2 or len(u)+len(v) < 41:
        raise ValueError("need equal counts of at least two and combined length at least 41")
    plan = layout(u, v)
    row = plan.build()
    boundary = len(plan.source)+3
    s = next(x for x in slots(plan) if x.index < len(u) and x.active == "1" and x.address == boundary)
    phase, w = list(TABLE.states(plan.source, boundary))[-1]
    if w[:3] != "100":
        raise AssertionError((boundary, w))
    before, halts = terminal(plan.source)
    later, edited_halts = terminal("0"+w[1:], phase)
    if halts or not edited_halts:
        raise AssertionError("bad source intervention")
    rest = plan.packets[plan.gap+s.index+1:]
    after = s.read+161+7140*len(rest)+170*rest.count("1")+1156*(len(plan.right)-41)
    _, cells = sample(row, [s.triple(s.read), (after, -12, 13)], flip=s.hit(s.read))
    if cells[0][:3] != "100" or cells[0][7] != "1" or cells[1] != MARKER:
        raise AssertionError(("one cell", cells))
    ordinary = alarm(plan, row)
    edited = alarm(plan, row, flip=s.hit(s.read))
    if ordinary is not None or edited is None or edited > after:
        raise AssertionError(("first hit", ordinary, edited, after))
    return Cut(boundary, s.index, s.hit(s.read), ordinary, edited, after, before, boundary+later)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", nargs="?", default="0")
    parser.add_argument("right", nargs="?", default="1")
    parser.add_argument("--all-seams", action="store_true")
    parser.add_argument("--cut", action="store_true", help="single-site diagnostic on a long tie")
    args = parser.parse_args()
    if args.cut:
        print(fault(args.left, args.right))
    else:
        print(replay(args.left, args.right, all_seams=args.all_seams))


if __name__ == "__main__":
    main()
