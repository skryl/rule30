"""Eight-tick writes and four-tick reads on a growing bank of Rule 30 rays.

Low bit first. Ray j occupies physical site t-j at tick t. For a programmed
bank, replay the part of the growing-clock theorem that uses the first 64
ticks of the initial patch. For a single 1, the first controller runs
continuously and the --remote option finds a separate finite example.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, pack
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class State:
    mode: int
    hand: int
    y: int
    z: int
    u: int
    v: int

    def __post_init__(self):
        if any(b not in (0, 1) for b in self.values):
            raise ValueError("Controller and register values must be bits")

    @property
    def values(self):
        return self.mode, self.hand, self.y, self.z, self.u, self.v

    @classmethod
    def parse(cls, word):
        if len(word) != 6 or set(word) - {"0", "1"}:
            raise ValueError("Supply six bits in mode, hand, Y, Z, U, V order")
        return cls(*map(int, word))

    @property
    def address(self):
        return self.mode ^ self.hand

    @property
    def port(self):
        return self.mode & self.hand

    @property
    def result(self):
        """Scratch expected four ticks after this state, using the last write."""
        d = self.address
        records = self.y, self.z
        mask = 1 if self.mode else self.hand ^ records[d]
        return (self.u, self.v)[self.port] ^ records[1-d] ^ mask

    def next(self):
        m, a, y, z, u, v = self.values
        if m:
            change_u = 0
            change_v = 1 ^ ((y if a else 1-y) & z)
        elif a:
            change_u = 1 ^ y ^ z
            change_v = z ^ (y & (1-u))
        else:
            change_u = 1-z
            change_v = 1-z if y else u
        return State(m, 1-a, y ^ (1-self.address), z ^ self.address,
                     u ^ change_u, v ^ change_v)

    def word(self):
        return pack((0, 1-self.mode, 0, self.mode, self.hand, self.y, self.z, self.u, self.v))


def setup(states):
    """Include the rightmost bit of the empty bank, also used as the end mark."""
    row = 1 << (200 * len(states))
    for i, s in enumerate(states):
        row |= (1 | (s.word() << 2)) << (180 + 200*i)
    return row


def read(row, base):
    c, b, d, m, a, y, z, u, v = bits(row >> (base+1), 9)
    if c or d or b == m or (row >> base) & 1:
        raise ValueError("The wall has not reached a ready phase")
    return State(m, a, y, z, u, v)


def discover(row, source):
    """Find the first equal pair after a one and the next ready phase."""
    if source < 0 or not (row >> source) & 1:
        raise ValueError("The source must be a one")
    j = source+1
    while (row ^ (row >> 1)) >> j & 1:
        j += 1
    for delay in range(8):
        try:
            return j, delay, read(direct(row, j+10, delay), j)
        except ValueError:
            pass
    raise ValueError("The source did not stay isolated long enough")


@dataclass(frozen=True)
class Operation:
    start: State
    after: State
    response: int
    changed: int


def operation(row, base):
    """Literal local ticks. The last field is a separate one-cell comparison."""
    width = base+10
    s = read(row, base)
    control = direct(row, width, 2) >> (base+5) & 1
    written = direct(row, width, 8)
    p = read(written, base)
    if control != 1-s.address or p != s.next():
        raise AssertionError(("write", base, s, p, control))
    port = base+8+p.port
    response = direct(written, width, 4) >> port & 1
    edited = written ^ (1 << (base+6+s.address))
    changed = direct(edited, width, 4) >> port & 1
    if response != p.result or changed == response:
        raise AssertionError(("read", base, s, p, response, changed))
    return Operation(s, p, response, changed)


def bank(states, n):
    """The installed records at growing sweep n, via the proved 64-tick law."""
    if n < 0:
        raise ValueError("Need a nonnegative sweep number")
    x = direct(setup(states), 200*len(states)+1, 8*(n % 8))
    return tuple(operation(x, 200*i+181) for i in range(len(states)))


def remote(level):
    """A short direct sample of the isolation mechanism on the one-cell orbit.

    The full growing schedule starts much later. No long-clock jump is
    simulated here. The clipping width is checked before using the result.
    """
    if level < 1:
        raise ValueError("Need a positive launch exponent")
    width = 128
    while True:
        x = direct(1, width, 1 << level)
        tail = x ^ 1
        if tail:
            source = (tail & -tail).bit_length()-1
            j, delay, _ = discover(x, source)
            if j+10 <= width:
                break
        width *= 2
    if 2*(delay+12) >= source:
        raise ValueError("Short gap for a full write and read. Try --remote 16")
    return source, j, delay, operation(direct(x, width, delay), j)


def check_native(row, base, tick, op):
    """Independent physical light-cone replay, including the selected edit."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    queries = [(tick+t, tick+t-base-9, 9) for t in (0, 2, 8, 12)]
    name, values = sample(row, queries)
    a, b, c, d = map(lambda w: int(w, 2), values)
    if a != op.start.word() or c != op.after.word() or (b >> 4 & 1) == op.start.address:
        raise AssertionError(("native write", name, values, op))
    flip = tick+8, tick+8-base-6-op.start.address
    _, alt = sample(row, queries[-1:], flip=flip)
    port = 7+op.after.port
    if (d >> port & 1) != op.response or (int(alt[0], 2) >> port & 1) != op.changed:
        raise AssertionError(("native read", name, values, op, alt))
    return name


def report(i, op):
    s, p = op.start, op.after
    print(f"  {i}  {s.mode}{s.hand}  {s.y}{s.z} -> {p.y}{p.z}  "
          f"write {'YZ'[s.address]}  read on {'UV'[p.port]} = {op.response}  "
          f"comparison = {op.changed}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("states", nargs="*", type=State.parse, metavar="MAYZUV")
    parser.add_argument("--sweeps", type=int, default=8)
    parser.add_argument("--remote", type=int, metavar="LEVEL")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.sweeps < 1 or (args.remote is not None and args.states):
        parser.error("Use positive sweeps. Remote samples use the single 1")
    if args.remote is not None:
        d, j, delay, op = remote(args.remote)
        t = (1 << args.remote) + delay
        print(f"Direct launch at 2^{args.remote}, source ray {d}, pair at {j}, delay {delay}")
        report(t, op)
        if args.native:
            print("Native replay", check_native(Row("1"), j, t, op))
        return
    print("Initial bank via its prefix period" if args.states else "Direct ticks from a single 1")
    x = setup(args.states)
    row = Row(bin(x)[2:], 1-x.bit_length())
    for n in range(args.sweeps):
        if args.states:
            t = 8*(n % 8)
            ops = bank(args.states, n)
        else:
            t = 6+8*n
            ops = (operation(direct(1, 11, t), 1),)
        print("Sweep", n)
        for i, op in enumerate(ops):
            report(i, op)
            if args.native:
                check_native(row, 200*i+181 if args.states else 1, t, op)
    if args.native:
        print("Native light-cone checks passed")


if __name__ == "__main__":
    main()
