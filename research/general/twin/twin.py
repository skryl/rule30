"""Three passes over a Rule 30 comparator or logic program.

Input strings and all displayed cells are in execution order, starting
at the rightmost site. Python computes the exact inverse-scan samples.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.ring_scan.ring_scan import Tail, pack, scan, text

HEADER = "10v0100"
WORD = "a100011b0011101111110101101100x11100101110"
TRAILER = "10111011"
SIZE = len(WORD)
assert SIZE == 42


def binary(s):
    if set(s) - set("01"):
        raise ValueError("Expected a string of bits.")
    return tuple(map(int, s))


def index(k):
    return 7 + SIZE * k


def packet(a, b, neg):
    return binary(WORD.translate(str.maketrans({"a": str(a), "b": str(b), "x": str(neg)})))


def gate(h, e, s):
    out = list(packet(1, 1, 1-s))
    out[7:10] = (1-h, h, h)
    out[20:22] = (e, 1-e)
    return tuple(out)


def seed(words, initial=1, trailer=False):
    if initial not in (0, 1):
        raise ValueError("The input carry must be a bit.")
    head = binary(HEADER.replace("v", str(initial)))
    body = tuple(b for w in words for b in w)
    return head + body + (binary(TRAILER) if trailer else ())


def compare(a, b, trailer=False):
    if len(a) != len(b):
        raise ValueError("The two strings must have equal width.")
    return seed([packet(x, y, 1) for x, y in zip(binary(a), binary(b))], 1, trailer)


def program(h, e, s, initial=1, trailer=False):
    if len(h) != len(e) or len(e) != len(s):
        raise ValueError("The three strings must have equal width.")
    return seed([gate(*w) for w in zip(binary(h), binary(e), binary(s))], initial, trailer)


def replace(word, edits):
    result = list(word)
    for i, value in edits.items():
        if not 0 <= i < len(word) or value not in (0, 1):
            raise ValueError("Invalid ray or bit.")
        result[i] = value
    return tuple(result)


@dataclass(frozen=True)
class Samples:
    start: tuple
    first: tuple
    second: tuple
    third: tuple

    def column(self, offset, n):
        if not 0 <= offset < SIZE:
            raise ValueError("Offset lies outside the packet.")
        return tuple(text(row[index(k)+offset] for k in range(n))
                     for row in (self.start, self.first, self.second, self.third))


def run(seed_bits, first=None, second=None):
    """Perform both optional diagnostics after recording the original bits."""
    y = scan(seed_bits)[0]
    z = scan(replace(y, first or {}))[0]
    w = scan(replace(z, second or {}))[0]
    return Samples(seed_bits, y, z, w)


def mask(a, b, neg, h, e, m, d, v):
    """Closed formula for even a simultaneous two-time intervention."""
    g = a ^ b
    if not g:
        middle = v ^ m
    elif not h:
        middle = 1
    elif m:
        middle = (1-a) | v
    else:
        middle = 1-v
    return (middle | (1-d)) ^ neg


def verify_packet(a, b, neg, h, e, m, d, v):
    run0 = seed([packet(a, b, neg)], v)
    j = index(0)
    out = run(run0, {j+7: h, j+20: e}, {j+7: m, j+26: d})
    assert out.first[j+7] == out.first[j+19] == out.first[j+20] == a ^ b
    assert out.second[j+7] == 1-h
    assert out.second[j+26] == 1-((a ^ b) | e)
    assert out.third[j+7] == (m ^ (1-v))
    assert out.third[j+41] == mask(a, b, neg, h, e, m, d, v)


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--compare", nargs=2, metavar=("A", "B"))
    mode.add_argument("--program", nargs=3, metavar=("OPERAND", "RESET", "SIGN"))
    parser.add_argument("--carry", type=int, choices=(0, 1), default=1)
    parser.add_argument("--repair", type=int, help="Set comparison copy 26 of this packet to one.")
    parser.add_argument("--trailer", action="store_true")
    args = parser.parse_args()
    if args.compare:
        x = compare(*args.compare, args.trailer)
        n = len(args.compare[0])
    else:
        x = program(*args.program, args.carry, args.trailer)
        n = len(args.program[0])
    edits = {}
    if args.repair is not None:
        if args.program or not 0 <= args.repair < n or args.trailer:
            parser.error("Use --repair on a valid packet of the plain comparator.")
        edits[index(args.repair)+26] = 1
    out = run(x, second=edits)
    print("Initial packed integer", hex(pack(x)))
    print("Sample ticks", *(f"2^{index(n)+r-1}-{r}" for r in range(1, 4)))
    print("Offset   initial   first   second   third")
    for k in [0, 7, 20, 26, 41]:
        print(f"{k:6d}  ", "   ".join(out.column(k, n)))
    if edits:
        print("One diagnostic change after the second read", edits)
    if args.trailer:
        z = Tail(x, (0,))
        for r in range(1, 5):
            z = z.next()
            print(f"Scan {r} eventual period", text(z.period))


if __name__ == "__main__":
    main()
