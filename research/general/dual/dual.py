"""Two independently writable raw bits in a repeated Rule 30 computation.

Each byte selects all four entries of a two-bit update table. The least
significant bit of a pair is the first register. In the display, the
first register is printed first. Rays increase from right to left.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.general.ring_scan.ring_scan import bits, pack, push, scan
from research.general.twin_relay.twin_relay import back_int

STRIDE = 70
EMIT = 630571666023
LABEL = (28418207376, 28418207822, 30743053234, 30743049723)
CURRENT = ((0, 0, 2), (0, 2, 0), (2, 2, 1), (2, 0, 2))
NEXT = ((2, 1, 2), (2, 2, 1), (0, 2, 0), (2, 0, 2))
DONE = (0, 2, 0)
RESET = (1, 0, 0)
FEEDBACK = 0x7A

# Each word's low bit is its first physical ray. Index by opcode.
WORDS = (
    0x06A14000, 0x0C0BD000, 0x3299FA00, 0x3255E000, 0x327DA000, 0x35517800,
    0x311DDF60, 0x34217800, 0x3B140400, 0x311F3F80, 0x32525E00, 0x35518C00,
    0x06F44000, 0x35B57800, 0x32501700, 0x35556000, 0x06AA6000, 0x0C5E2000,
    0x32546C00, 0x07C6D000, 0x30A94000, 0x30AAC000, 0x311F2E00, 0x35791000,
    0x311F7100, 0x311F2700, 0x32785C00, 0x31D04B40, 0x342A3000, 0x35791800,
    0x35819180, 0x0D2F1000, 0x32543000, 0x32579F00, 0x32529200, 0x32B50700,
    0x310E6800, 0x311A1300, 0x313E5300, 0x31D126E0, 0x32524900, 0x311F7980,
    0x32997680, 0x326D7DE0, 0x32664800, 0x31D220E0, 0x311F3C80, 0x3B1EB980,
    0x342A6000, 0x356FD800, 0x3257B600, 0x34368000, 0x35784000, 0x358CB873,
    0x311CC600, 0x327A1000, 0x32504800, 0x3279CB40, 0x3298F600, 0x3B113400,
    0x32BB4000, 0x35EBCC00, 0x32665F00, 0x35C8C000, 0x345DA000, 0x326D3000,
    0x32540D80, 0x326D7000, 0x356FF880, 0x0CFD6800, 0x310768E0, 0x35BF3800,
    0x326C5000, 0x31C66800, 0x3247B700, 0x37334E00, 0x06A3C000, 0x30BC4000,
    0x326D3600, 0x35788000, 0x356EA0C0, 0x0C66A000, 0x326D1C00, 0x3552D800,
    0x30A4D800, 0x30A14000, 0x31351C00, 0x35529000, 0x326D6C00, 0x375AA000,
    0x31305C00, 0x3599D000, 0x3555D800, 0x30A02000, 0x35EFEE00, 0x3552F000,
    0x326C2600, 0x311A2100, 0x311CCE80, 0x313E2E00, 0x35AFAED8, 0x3540A600,
    0x311A9200, 0x3B2045C0, 0x311C6F00, 0x37A5C100, 0x35E72300, 0x379D2E00,
    0x35E98700, 0x354B4600, 0x378F2300, 0x3544B800, 0x358C9873, 0x35B44000,
    0x31D319E6, 0x3554C000, 0x326ED000, 0x30906000, 0x375AAE00, 0x30BD0000,
    0x31349A00, 0x373DC800, 0x37A5E000, 0x35E21000, 0x35541800, 0x35794000,
    0x35E86200, 0x35F1A000, 0x310DE200, 0x32797700, 0x32524E00, 0x32541800,
    0x39BC3800, 0x310D5C00, 0x311F14C0, 0x35B81CE0, 0x324F3240, 0x313E9977,
    0x3298A980, 0x329DA640, 0x3254C000, 0x358C9877, 0x32E36500, 0x32668300,
    0x311F09C0, 0x310F8040, 0x326D68C0, 0x31C6D180, 0x31C665C0, 0x311C6A00,
    0x31303900, 0x35E72E00, 0x311DBCE0, 0x313E4400, 0x37A090C0, 0x35E0A6E0,
    0x358CB877, 0x36315300, 0x358CA600, 0x3598B800, 0x35E0DB60, 0x32782D80,
    0x3252B900, 0x3792C600, 0x311FED80, 0x375AA180, 0x37C18400, 0x35E56C00,
    0x3254D200, 0x311CD200, 0x3780A800, 0x37FEBC00, 0x3255C600, 0x35E20F00,
    0x3780A000, 0x37AAB800, 0x3253F800, 0x32796300, 0x32664600, 0x37223800,
    0x34CCCE00, 0x326D63FE, 0x375BC800, 0x37F3A000, 0x326CF200, 0x377E7980,
    0x3543A800, 0x37809000, 0x32536B18, 0x377E9A00, 0x37BC4000, 0x36ED0000,
    0x345F2000, 0x32436B18, 0x329F4700, 0x34223000, 0x07C5B400, 0x0F955C00,
    0x326DCB40, 0x320BC800, 0x3723A000, 0x311F3A30, 0x358C5E00, 0x32662800,
    0x30DA2000, 0x344F9000, 0x35B0B800, 0x35B14000, 0x32668000, 0x327F2000,
    0x310E646C, 0x325E4000, 0x35E1C000, 0x3087A000, 0x375A4700, 0x35EA4000,
    0x326DE660, 0x326D0000, 0x35E7B000, 0x36344000, 0x30BC8000, 0x325F3240,
    0x373D1B00, 0x30DA0000, 0x32452C00, 0x35E46300, 0x32533400, 0x35518000,
    0x326D6BFE, 0x37A7B000, 0x35E9A000, 0x35EB0800, 0x32536B40, 0x37DAD180,
    0x37B91800, 0x35564000, 0x35E9B800, 0x354B1800, 0x35EFF880, 0x35E5C000,
    0x32556000, 0x308DD800, 0x3254F980, 0x35550000, 0x356EC000, 0x35E2DB60,
    0x377EB600, 0x35428000, 0x35B29A00, 0x37A98C00, 0x35EEA0C0, 0x36614000,
    0x359B6000, 0x35571000, 0x35EFD000, 0x34910000,
)

# The two opcodes differ in just the indicated bit of their physical words.
MODES = {
    "first": (17, 160, 245),
    "second": (23, 68, 238),
    "right": (23, 80, 250),
    "left": (20, 136, 221),
    "guard": (11, 181, 228),
    "add": (20, 193, 188),
    "cell": (13, 141, 156),
}


def pair(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("Use two bits.")
    return a + 2*b


def shown(u):
    return f"{u & 1}{u >> 1}"


def digits(s):
    if len(s) != 2 or any(b not in "01" for b in s):
        raise ValueError("Use a two-bit register, with the first bit first.")
    return pair(int(s[0]), int(s[1]))


def table(f):
    return sum(pair(*f(u & 1, u >> 1)) << (2*u) for u in range(4))


def action(f, u):
    if not (0 <= f < 256 and 0 <= u < 4):
        raise ValueError("Invalid instruction or pair.")
    return f >> (2*u) & 3


def literal(mode, value):
    """Use exactly one fresh operand ray in this instruction."""
    if mode not in MODES or value not in (0, 1):
        raise ValueError("Choose an existing mode and a single bit.")
    return MODES[mode][1 + value]


def adder(a, b, n):
    """Generate the load and add instructions, least significant bit first."""
    if n < 0 or not (0 <= a < 1 << n and 0 <= b < 1 << n):
        raise ValueError("Use unsigned operands fitting the chosen width.")
    return [code for i in range(n) for code in (
        literal("first", a >> i & 1), literal("add", b >> i & 1)
    )]


def address(k):
    return STRIDE*k


def width(h, r):
    return 152 + 72*h + 24*r


def sample(h, r):
    return "0" if r == 0 else f"2^{width(h, r)}-{r}"


def front(f, z):
    if not 0 <= f < 256:
        raise ValueError("Use a byte for each instruction.")
    # Incoming carries for the second block are warm, cold, cold.
    retreat = push(push(push(z))) ^ 1
    hand = EMIT | (retreat << 40)
    return WORDS[f] | (back_int(hand) << 30)


def stream(ops, size, default=FEEDBACK):
    """Pack the exact requested prefix of the instruction stock."""
    if size < 0:
        raise ValueError("Negative width.")
    z = 0
    for k in reversed(range((size+STRIDE-1)//STRIDE)):
        z = front(ops[k] if k < len(ops) else default, z)
    return z & ((1 << size)-1)


def set_pair(z, i, u):
    if not 0 <= u < 4:
        raise ValueError("Invalid pair.")
    mask = (1 << (i+12)) | (1 << (i+32))
    return (z & ~mask) | ((u & 1) << (i+12)) | ((u >> 1) << (i+32))


def ports(w, i):
    return pair(w[i+12], w[i+32])


def seed(ops, v, size, default=FEEDBACK):
    """The two literal starting bits are on rays 12 and 32."""
    if size < 0:
        raise ValueError("Negative width.")
    x = set_pair(LABEL[0], 0, v) | (stream(ops, max(0, size-40), default) << 40)
    return bits(x, size)


def patch(ops, v):
    return seed(ops, v, 40+82*len(ops))


def block(q, x):
    state = []
    for a in q:
        x, b = scan(x, a)
        state.append(b)
    return tuple(state), x


def cases():
    """Return the 110-ray first packet for each native replay test."""
    for f in range(256):
        for u in range(4):
            x = pack(seed([f], u, 110))
            yield f"{x >> 64:x} {x & ((1 << 64)-1):016x}"


def certificate():
    """Check all instructions, all initial states and all incoming carries."""
    triples = list(product(range(3), repeat=3))
    assert len(WORDS) == len(set(WORDS)) == 256
    for f, w in enumerate(WORDS):
        assert 0 <= w < 1 << 30
        for u in range(4):
            q, y = block(CURRENT[u], bits(w, 30))
            assert q == DONE
            v = action(f, u)
            assert all(block(t, y)[0] == NEXT[v] for t in triples)
    for u in range(4):
        q, y = block(NEXT[u], bits(EMIT, 40))
        assert q == RESET and pack(y) == LABEL[u]
        assert ports(y, 0) == u
        for v in range(4):
            z = bits(set_pair(pack(y), 0, v), 40)
            assert all(block(t, z)[0] == CURRENT[v] for t in triples)
    for slot, f, g in MODES.values():
        assert WORDS[f] ^ WORDS[g] == 1 << slot
        assert WORDS[f] >> slot & 1 == 0


@dataclass(frozen=True)
class Step:
    stage: int
    incoming: int
    opcode: int
    writes: tuple
    result: int
    date: str
    sum_ray: int


def execute(ops, v, count, change=None, default=FEEDBACK):
    """Six inverse scans per update, with an optional diagnostic intervention."""
    if count < 0 or change is not None and not 0 <= change[0] < count:
        raise ValueError("Use a nonnegative count and an existing intervention stage.")
    h = count if change is not None else 0
    x = seed(ops, v, width(h, 6*count), default)
    for k in range(count):
        i = address(k)
        f = ops[k] if k < len(ops) else default
        if change is not None and change[0] == k:
            v = change[1]
            x = bits(set_pair(pack(x), i, v), len(x))
        assert ports(x, i) == v
        assert pack(x[i+40:i+70]) == WORDS[f]
        writes = []
        for r in range(1, 7):
            x, _ = scan(x)
            if r >= 3:
                writes.append(ports(x, i+70))
        u = action(f, v)
        assert writes == [0, 1, pair(1-(u >> 1), 1), u]
        assert pack(x[i+70:i+110]) == LABEL[u]
        yield Step(k, v, f, tuple(writes), u, sample(h, 6*k+6), x[i+70+9])
        v = u


def add(a, b, n, carry=0):
    """Sample the physical sum rays and the last high port."""
    ops = adder(a, b, n)
    start = pair(0, carry)
    result = 0
    for step in execute(ops, start, 2*n):
        if step.stage % 2:
            result |= step.sum_ray << (step.stage//2)
            carry = step.writes[-1] >> 1
    return result, carry


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--ops", default="", help="Consecutive two-digit hex opcodes.")
    parser.add_argument("--start", default="11", help="Two bits in ray order.")
    parser.add_argument("--more", type=int, default=6, help="Additional NAND updates.")
    parser.add_argument("--set", nargs=2, metavar=("K", "AB"),
                        help="Diagnostic replacement of the raw pair at stage K.")
    parser.add_argument("--check", action="store_true", help="Check the full certificate.")
    parser.add_argument("--cases", action="store_true",
                        help="Emit first-packet prefixes for tests/native/dual_replay.cpp.")
    parser.add_argument("--add", nargs=2, metavar=("A", "B"), type=int,
                        help="Add two nonnegative integers using the physical sum rays.")
    args = parser.parse_args()
    if args.cases:
        print(*cases(), sep="\n")
        return
    if args.check:
        certificate()
        print("Checked 256 tables, four input pairs and 27 incoming triples.")
    if args.add is not None:
        a, b = args.add
        if a < 0 or b < 0:
            parser.error("Use nonnegative integers.")
        n = max(1, a.bit_length(), b.bit_length())
        value, carry = add(a, b, n)
        print(f"{a} + {b} = {value + (carry << n)} "
              f"({n} low bits {value:0{n}b}, carry {carry})")
        return
    if args.more < 0:
        parser.error("Use a nonnegative extension.")
    ops = list(bytes.fromhex(args.ops))
    start = digits(args.start)
    change = (int(args.set[0]), digits(args.set[1])) if args.set else None
    p = patch(ops, start)
    print(f"Initial {len(p)}-ray patch", hex(pack(p)))
    print("Stage   Input rays    In  Code  Successive output writes    Output date")
    for step in execute(ops, start, len(ops)+args.more, change):
        i = address(step.stage)
        marks = "  ".join(map(shown, step.writes))
        print(f"{step.stage:5d} {i+12:6d} {i+32:6d}   {shown(step.incoming)}   "
              f"{step.opcode:02X}       {marks}         {step.date}")


if __name__ == "__main__":
    main()
