"""Arbitrary two-counter tables on an adaptively sampled Rule 30 orbit.

The post-write observation consists of the measured lower edge and the
suffix from the active address to zero. No earlier snapshot is needed.
See README.md for scope and the Lean proofs.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_fresh.compass_growth_counter_fresh import advance
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import State, snapshot, validate


def level(k, m):
    return max(k.bit_length(), 2*m+4)


def encode(c):
    def group(n):
        return "".join("1"+bit for bit in f"{n:b}"[::-1])+"0"

    if min(c) < 0:
        raise ValueError("negative label or register")
    return group(c.pc)+group(c.x)+f"{c.y:b}"[::-1]


@lru_cache(maxsize=256)
def calibration(a, index):
    """Nearest occupied ray below the offset seed after 2**index ticks."""
    seed = advance(1, a)
    width = max(16, 3*index)
    while True:
        word = evolve(seed << width, 1 << index)
        if word >> width != seed:
            raise AssertionError("suffix failed to return")
        lower = word & ((1 << width)-1)
        if lower:
            return width+1-lower.bit_length()
        width *= 2


@dataclass(frozen=True)
class Header:
    prior: int
    label: int
    total: int
    distance: int
    radix: int

    @property
    def ray(self):
        return -self.prior-self.distance

    @property
    def start(self):
        b = self.radix
        return b*(b*(b*(b+self.label)+self.total)+self.distance)


def header(k, width):
    if width < 1:
        raise ValueError("need positive occupied width")
    power = (width.bit_length()-1)//4
    b = 1 << power
    h = width//(2*b)
    q, m, d = h//b//b % b, h//b % b, h % b
    w = power-1-level(k, m)
    if h//(b**3) != 1 or q > k or w < 0 or d <= 2*m+4:
        raise ValueError("invalid header")
    return Header(w, q, m, d, b)


@dataclass(frozen=True)
class Launch:
    address: Header
    date: int

    def suffix(self, tick):
        """Exact clipped orbit at any absolute tick after the offset seed."""
        a = self.address.prior//2
        if tick < a:
            raise ValueError("tick precedes offset")
        d = self.address.distance
        word = evolve(advance(1, a) << d, (tick-a) % self.address.radix)
        return format(word, f"0{1-self.address.ray}b")[::-1]


def plan(table, c, width=0):
    """Plan one launch from a decoded target and measured post-write width."""
    validate(table, c)
    return place(len(table)-1, c, table[c.pc][0], width)


def place(k, c, opcode, width):
    """The header label may include the program as well as the active PC."""
    if width < 0:
        raise ValueError("negative width")
    m = c.x+c.y
    l = level(k, m)
    a = max(0, max(0, width.bit_length()-1)//4+1-l)//2
    index = 2*a+l
    d = calibration(a, index)
    addr = Header(2*a, c.pc, m, d, 2 << index)
    active = c.y if opcode.endswith("Y") else c.x
    tick = a+addr.start+(d-1)//2-active
    if 2*tick <= width or header(k, 2*tick) != addr:
        raise AssertionError("date or radix")
    return Launch(addr, tick)


@dataclass(frozen=True)
class Window:
    """The measured lower edge is at -width. Suffix ends at ray zero."""

    width: int
    suffix: str

    def __post_init__(self):
        if not binary(self.suffix) or self.width < len(self.suffix)-1:
            raise ValueError("bad observation")

    @classmethod
    def capture(cls, table, row):
        """Extract the post-write measurement from a padded full finite row."""
        if row.left != "0" or row.right != "0" or "1" not in row.data:
            raise ValueError("need nonempty finite row")
        if row.start+row.data.rindex("1") > 0:
            raise ValueError("nonblank upper exterior")
        width = -(row.start+row.data.index("1"))
        ray = header(len(table)-1, width-2).ray
        return cls(width, cone(row, ray, 1))

    def flip(self, port):
        j = len(self.suffix)-1+port
        if not 0 <= j < len(self.suffix):
            raise ValueError("site outside suffix")
        return Window(self.width, self.suffix[:j]+str(int(self.suffix[j]) ^ 1)+self.suffix[j+1:])


@dataclass(frozen=True)
class Decision:
    state: State
    port: int
    bit: int
    target: State
    alarm: bool


def observe(table, post):
    """Read a post-write row, including the case of a one-site override."""
    h = header(len(table)-1, post.width-2)
    return read_instruction(table, h, h.label, post)


def read_instruction(table, h, label, post):
    """The unwrapped label is separate from the raw header digit."""
    width = post.width-2
    op, *args = table[label]
    ray = h.ray
    tip = 2*h.start-width
    port = ray if op.startswith("dec") else tip-1
    if len(post.suffix) < 1-ray or not ray <= port < 0:
        raise ValueError("missing active suffix or invalid address")
    bit = int(post.suffix[port-1])
    # The old port was blank. Invert the other sites from right to left.
    old = [0]*(3-ray)
    for i in range(0, ray-1, -1):
        if i != port:
            old[i-ray] = int(post.suffix[i-1]) ^ (old[i-ray+1] | old[i-ray+2])
    gap = old.index(1, 1)-1
    if (ray+gap+1 != tip or old[0] or not old[gap+2] or gap//2 > h.total):
        raise ValueError("invalid recovered marker")
    a = gap//2
    x, y = (h.total-a, a) if op.endswith("Y") else (a, h.total-a)
    c = State(label, x, y)
    validate(table, c)
    if op == "incX":
        target = State(args[0], x+bit, y)
    elif op == "incY":
        target = State(args[0], x, y+bit)
    elif op == "decX":
        target = State(args[bit], max(0, x-1+bit), y)
    elif op == "decY":
        target = State(args[bit], x, max(0, y-1+bit))
    else:
        target = c
    return Decision(c, port, bit, target, op == "halt" and bool(bit))


def raw(launch, tick):
    """A second implementation uses powers of two from the marker orbit."""
    h = launch.address
    n = h.radix.bit_length()-1
    value = snapshot(tick, n) & ((1 << (1-h.ray))-1)
    return format(value, f"0{1-h.ray}b")


@dataclass(frozen=True)
class Visit:
    date: int
    post: Window
    read: Decision


def replay(table, c, count):
    """Run the unedited trajectory. Dates are absolute from the marker.

    Each date after the first is selected using only the post-write row
    and the table. The ordinary suffix check must always succeed.
    """
    if count < 0:
        raise ValueError("negative count")
    launch = plan(table, c)
    for n in range(count):
        t = launch.date
        prior = raw(launch, t)
        current = raw(launch, t+1)
        if prior != launch.suffix(t) or current != launch.suffix(t+1):
            raise AssertionError("independent suffix replays disagree")
        post = Window(2*(t+1), current)
        event = observe(table, post)
        yield Visit(t, post, event)
        if n+1 < count:
            launch = plan(table, event.target, post.width)
            if raw(launch, t+1) != launch.suffix(t+1):
                raise AssertionError("ordinary orbit failed the suffix check")


def intervene(table, visit):
    """Select the other bit. Return its decision and first suffix check."""
    post = visit.post.flip(visit.read.port)
    event = observe(table, post)
    candidate = plan(table, event.target, post.width)
    accepted = visit.read.port < candidate.address.ray
    return event, accepted


def full_check(backend="auto"):
    """Complete ordinary cone for the smallest input, including extra padding."""
    table = (("decX", 0, 0),)
    visit, = replay(table, State(0, 0, 0), 1)
    t = visit.date+1
    name, (word,) = sample(Row("1"), [(t, -t-3, 2*t+7)], backend)
    window = Window.capture(table, Row(word, -2*t-3))
    if window != visit.post or observe(table, window) != visit.read:
        raise AssertionError("full cone disagrees with the sparse replay")
    return name, t, len(word)


EXAMPLE = (("decX", 1, 2), ("incY", 0), ("decY", 3, 4), ("incX", 2), ("halt",))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--count", type=int, default=7)
    parser.add_argument("--full", action="store_true", help="also check the smallest complete cone")
    args = parser.parse_args()
    for visit in replay(EXAMPLE, State(0, args.x, args.y), args.count):
        print(visit.date, visit.read)
    if args.full:
        print("full cone", *full_check())
