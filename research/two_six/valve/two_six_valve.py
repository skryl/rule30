"""Physical two-counter zero gate and its continuation on a Rule 30 strip.

The external clock searches for the literal input packet. The continuation
gets a fresh finite piece of the reply row, with no saved digits, cycle
history or reference to the old row. It reads its branch bit from site 16
measured westward from the moving rightmost one.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_six.overview.two_six import gate, initial
from research.two_six.log.two_six_log import DEFAULT_RAYS, LimitError, Stream, _room, bits, encode, parse
from research.two_six.rail.two_six_rail import Display, LaneReader, lane, window


def code(d, x):
    """Lean orientation, bit zero at the western end of the packet."""
    if not 0 <= d < 6 or x not in (0, 1):
        raise ValueError("need a base-six digit and one selector bit")
    return 65537+168*(d & 1)+53076*((d >> 1) & 1)+12288*(1-(d >> 2))+2*x


def evolve(q, t):
    """Packet evolution, clipped on the west."""
    for _ in range(t):
        q ^= (q >> 1) | (q >> 2)
    return q


def seek(image, digit, x):
    q = code(digit, x)
    for i in range(256):
        if image == q:
            return i
        image = evolve(image, 1)
    raise ValueError("missing valve phase")


def install(table, state, max_rays=DEFAULT_RAYS):
    key = encode(table, initial(table, state))
    _room(len(key), max_rays)
    row = lane((0,)*5+key, max_rays)
    return row, Orbit(int(row.data, 2)).phase(key)


class ValveReader(LaneReader):
    def recover(self):
        if self.bits:
            raise ValueError("reader has already consumed some bits")
        for _ in range(5):
            self.bit()
        self.bits.clear()
        self.limit -= 5
        return super().recover()


def observe(v, max_rays=DEFAULT_RAYS):
    try:
        return ValveReader(v, max_rays).inspect() is not None
    except LimitError:
        raise
    except ValueError:
        return False


class Plan(NamedTuple):
    size: int
    pc: int
    op: tuple
    count: int
    width: int
    elapsed: int

    @property
    def address(self):
        return self.size*(2+2*self.size)+3*self.count

    def choose(self, bit):
        op, *args = self.op
        if op == "decX" or op == "decY":
            if bit:
                return args[1], "stay"
            return args[0], "half" if op == "decX" else "third"
        if op == "incX" or op == "incY":
            return args[0], "twice" if op == "incX" else "triple"
        return self.pc, "stay"


def plan(s, t):
    table, offset = s.header(t)
    if not offset:
        raise ValueError("need a stored program")
    ds = s.payload(t, offset)
    pc, digits = parse(ds, len(table))[-1]
    op = table[pc]
    image = sum(s.orbit.bit(t, j) << (16-j) for j in range(17))
    arm = seek(image, digits[0], op[0] in ("incX", "decX"))
    return Plan(len(table), pc, op, len(ds), len(digits), arm+77)


class Reply(NamedTuple):
    value: int
    length: int

    @property
    def output(self):
        return (self.value >> 16) & 1

    def flip(self):
        return self._replace(value=self.value ^ (1 << 16))

    def trigger(self, selector):
        """On an armed strip, set just distance 15 and run the next 77 ticks."""
        if selector not in (0, 1):
            raise ValueError("invalid selector")
        q = (self.value & ~(1 << 15)) | (selector << 15)
        return Reply(advance(q, 77, (1 << self.length)-1), self.length)

    def read(self, j):
        if not 0 <= j < self.length:
            raise LimitError(f"reply strip ends before site {j}")
        return (self.value >> j) & 1


def snapshot(s, t, length=96):
    """Materialize a clipped physical row independently of the phase search."""
    if t < 0 or length < 17 or s.orbit.seed is None:
        raise ValueError("need a seed, a nonnegative tick and at least 17 cells")
    return Reply(advance(s.orbit.seed, t, (1 << length)-1), length)


class Resume(Stream):
    """Times returned here are measured from the reply, including after edits."""

    def __init__(self, reply, max_rays=DEFAULT_RAYS):
        # Make read() fail on the first site beyond the supplied strip.
        self.orbit = Orbit.projected(reply.length, reply.read)
        self.max_rays = max_rays
        self.table = None

    def paint(self, c, letters):
        t = (1 << c.address)-c.elapsed
        if t <= 0:
            raise ValueError("gate took too long")
        target = bits(letters)
        _room(c.address+len(target), self.max_rays)
        for j, bit in enumerate(target, c.address):
            if self.orbit.digit(t, j) != bit:
                t += 1 << j
        return t

    def mark(self, c):
        q, _ = c.choose(self.orbit.bit(0, 16))
        ds = (6,)*(q+1)+((7,) if q < c.size-1 else ())
        t = self.paint(c, ds)
        return Display(t, q, c.address, ds, 1 << (c.address+3*len(ds)))

    def run(self, c):
        q, mode = c.choose(self.orbit.bit(0, 16))
        _room(c.address+3*(q+c.width+3), self.max_rays)
        i = c.address-3*c.width
        t = self.paint(c, (6, 7))
        end = c.address+3
        for _ in range(q):
            t = self.append(t, end, 6)
            end += 3
        previous = 0
        for k in range(c.width):
            digit = self.letter(t, i)
            higher = self.letter(t, i+3) if k+1 < c.width else 0
            t = self.append(t, end, gate(mode, previous, digit, higher))
            previous = digit
            i += 3
            end += 3
        return self.append(t, end, gate(mode, previous, 0, 0))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--operation", choices=("decX", "decY"), default="decX")
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--selector", action="store_true",
                        help="invert the launch selector instead of the output bit")
    args = parser.parse_args()
    table = ((args.operation, 0, 1), ("halt",))
    state = State(0, args.x, args.y)
    row, t = install(table, state, args.max_rays)
    s = Stream(row, max_rays=args.max_rays)
    c = plan(s, t)
    u = t+c.elapsed
    if args.selector:
        arm = snapshot(s, u-77, args.cells)
        a = arm.trigger(args.operation == "decX")
        other = arm.trigger(args.operation != "decX")
    else:
        a = snapshot(s, u, args.cells)
        other = a.flip()
    print("boot", t, "arm", u-77, "reply", u, "bit", a.output)
    for name, r in (("actual", a), ("flipped", other)):
        branch = Resume(r, args.max_rays)
        show = branch.mark(c)
        print(name, "bit", r.output, show._replace(time=u+show.time))
        print("distances", branch.orbit.rays[c.address:c.address+3*len(show.letters)])
        if name == "actual":
            width = 1+max(9+3*(5+len(encode(table, initial(table, state)))),
                          branch.orbit.distance(show.period.bit_length()-2))
            v = window(s.orbit, u+show.time, width)
            print("width", width, "accepted", observe(v, args.max_rays))


if __name__ == "__main__":
    main()
