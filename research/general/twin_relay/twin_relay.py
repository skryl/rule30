"""Repeated Boolean gates on a Rule 30 orbit with fixed periodic tails.

All tape indices increase from the right boundary toward the left.
The optional diagnostic changes one raw command at a retimed sample.
The simulation runs the exact inverse scans, avoiding enormous dates.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.ring_scan.ring_scan import bits, direct, pack, push, scan
from research.general.twin.twin import binary, gate, packet

HEAD = binary("10011")
KEY = binary("1010111010100010001000100")
HAND = binary("0011")
STRIDE = 42 + len(KEY) + len(HAND)
assert STRIDE == 71


@dataclass(frozen=True)
class Item:
    op: int
    bit: int
    literal: bool = False

    def __post_init__(self):
        if not (0 <= self.op < 16 and self.bit in (0, 1)):
            raise ValueError("Each gate needs a four-bit opcode and a one-bit operand.")
        if self.literal and self.op != 7:
            raise ValueError("Literal NAND mode requires opcode 7.")

    def apply(self, u):
        return (self.op >> (u + 2*self.bit)) & 1

    def word(self):
        if self.literal:
            return packet(self.bit, 1, 0)
        reset = int(self.apply(0) == self.apply(1))
        sign = self.apply(self.bit)
        return gate(self.bit, reset, sign)


FLIP = Item(6, 1)
NAND_FLIP = Item(7, 1, True)


def address(k):
    return 5 + STRIDE * k


def exponent(k):
    return 80 + 72*k


def date(k, horizon=0):
    if k == horizon == 0:
        return "0"
    return f"2^{exponent(k+horizon)}-{3*k}"


def back_int(z):
    """Three forward transforms with incoming states cold, hot, cold."""
    a = push(z)
    # With prior state hot, OR at sites zero and one always reads one.
    b = push(a) ^ 1 ^ (0 if a & 1 else 2)
    return push(b)


def prepare(w):
    return bits(back_int(pack(w)), len(w))


def stream(items, width, default=FLIP):
    """Exact prefix of the infinite instruction stock at width rays."""
    if width < 0:
        raise ValueError("Negative width.")
    z = 0
    n = (width + STRIDE - 1) // STRIDE
    # The last six outgoing bits can depend on unrequested input.
    # Truncating to width at the end gives the exact requested prefix.
    for k in reversed(range(n)):
        item = items[k] if k < len(items) else default
        front = pack(item.word() + KEY + HAND)
        z = front | (back_int(z) << STRIDE)
    return bits(z, width)


def seed(items, v, width, default=FLIP):
    if width < 0 or v not in (0, 1):
        raise ValueError("Bad initial bit or width.")
    return (HEAD + (1-v, 1, 0, 0) + stream(items, max(width-9, 0), default))[:width]


def stock_patch(items, v, default=FLIP):
    """Return one finite input patch. The rest equals the default stock."""
    return seed(items, v, 9 + 77*len(items), default)


def compiler(ops, data):
    if len(ops) != len(data):
        raise ValueError("Use one hex digit per data bit.")
    return [Item(int(f, 16), b) for f, b in zip(ops, binary(data))]


def literal(data):
    return [Item(7, b, True) for b in binary(data)]


@dataclass(frozen=True)
class Step:
    stage: int
    address: int
    raw_command: int
    operand_ray: tuple
    output: int
    next_command: int


def execute(items, v, count, default=FLIP, flip=None):
    """Apply a complete scan before reading each new packet.

    Every bit of the starting row is prepared before the first scan.
    The assertions compare the observed data against the gate equations.
    """
    if count < 0 or (flip is not None and not 0 <= flip < count):
        raise ValueError("Choose an existing command.")
    x = seed(items, v, exponent(count), default)
    for k in range(count):
        op = items[k] if k < len(items) else default
        i = address(k)
        if flip == k:
            x = x[:i] + (1-x[i],) + x[i+1:]
            v ^= 1
        assert x[i:i+4] == (1-v, 1, 0, 0)
        assert x[i+4:i+46] == op.word()
        y, _ = scan(x)
        z, _ = scan(y)
        t, _ = scan(z)
        marks = tuple(w[i+11] for w in (x, y, z, t))
        if not op.literal:
            assert marks == (1-op.bit, op.bit, 1-op.bit, v ^ op.bit)
        else:
            assert x[i+4] == op.bit
        out = t[i+45]
        cmd = t[i+71]
        assert out == op.apply(v) and cmd == 1-out
        yield Step(k, i, x[i], marks, out, cmd)
        x, v = t, out


def direct_first():
    """A full forward replay on a 78-ray prefix, without inverse stepping."""
    item = Item(10, 1)  # Return the incoming state.
    x = seed([item], 0, 78)
    y = pack(x)
    x3 = direct(y, 78, (1 << 26) - 3)
    assert direct(x3, 78, 3) == y
    expected = x
    for _ in range(3):
        expected = scan(expected)[0]
    assert x3 == pack(expected)
    return x3


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--nand", help="One literal NAND per operand.")
    mode.add_argument("--ops", help="A hex digit for each gate. Truth table index u+2*b.")
    mode.add_argument("--direct", action="store_true", help="Run 67,108,864 ordinary ticks.")
    parser.add_argument("--data", default="")
    parser.add_argument("--start", type=int, choices=(0, 1), default=1)
    parser.add_argument("--more", type=int, default=2,
                        help="Additional inverting packets after the finite list.")
    parser.add_argument("--flip", type=int, help="Diagnostic flip of one zero-based command.")
    args = parser.parse_args()
    if args.direct:
        x3 = direct_first()
        print("All 78 rays match after 67,108,861 forward ticks.")
        print("Answer", (x3 >> 50) & 1, "next raw command", (x3 >> 76) & 1)
        return
    if args.nand is not None:
        items, default = literal(args.nand), NAND_FLIP
    else:
        items, default = compiler(args.ops, args.data), FLIP
    count = len(items) + args.more
    if args.more < 0 or (args.flip is not None and not 0 <= args.flip < count):
        parser.error("Use a nonnegative extension and a valid flip index.")
    patch = stock_patch(items, args.start, default)
    print(f"Initial {len(patch)}-ray patch", hex(pack(patch)))
    delay = count if args.flip is not None else 0
    if args.flip is not None:
        print("One diagnostic command flip at stage", args.flip)
    print("Stage  Ray   Raw   B writes   Out   Next raw   Answer date")
    for z in execute(items, args.start, count, default, args.flip):
        marks = "".join(map(str, z.operand_ray))
        print(f"{z.stage:5d} {z.address:4d} {z.raw_command:5d}     {marks}   "
              f"{z.output:3d} {z.next_command:10d}   {date(z.stage+1, delay)}")


if __name__ == "__main__":
    main()
