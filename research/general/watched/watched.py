"""Watch a growing Rule 30 word without prescribing an answer time."""
import argparse
from dataclasses import dataclass

# Physical site 0 starts the seven-cell period.
WALL = "0010011"
ZONE = frozenset((
    53, 82, 309, 338, 565, 594, 821, 850, 1106, 1333, 1362, 1618, 1845,
    1874, 2101, 2130, 2357, 2386, 2613, 2642, 2869, 2898, 3026, 3154,
    3381, 3410, 3666, 3893, 3922, 4050,
))
GATES = (
    0x52, 0x3D22, 0x10502, 0x12FE6, 0xAE2, 0x187D, 0x3B45, 0x254D,
    0xE3FB5, 0x2344D, 0x405BD, 0x40762, 0x209D5, 0x736E6, 0x1E2, 0xEF,
)
SWITCH = (0x882A2, 0x88AA2)


CHOOSE = (
    0x04020103040201050402010301020100, 0x07080709070807060708070907080706,
    0x0D0C0B0A0D0C0B0A0D0C0B0A0B0C0B0A, 0x0F0E0F100F0E0F100F0E0F100F0E0F0E,
    0x11121113111211111112111311121111, 0x0E0F0E0F0E0F0E0E0E0F0E0F0E0F0E0E,
    0x140A140A140A140A140A140A140A140A, 0x16171615161716151617161516171615,
    0x19181918191818181918191819181818, 0x1B1A1B1C1B1A1A1C1B1A1B1C1B1A1A1A,
    0x0A0A0A0A0A0A0A0A0A0A0A0A0A0A0A0A, 0x15151517151515171515151715151515,
    0x1D1D1D111D1D1D111D1D1D111D1D1D11, 0x0E10100E0E10100E0E10100E1010100E,
    0x1F1E1F141F1E1E141F1E1F141F1E1E14, 0x22202116222020162220211621202016,
)
CONTROL = (
    0xFEDCBA9876543210, 0x98BAFEDC67541023, 0xDCFEBA9832105476, 0x76543210BA98FEDC,
    0x10327654EFDC98AB, 0x76543210FEDCBA98, 0xEFCDBA9876542301, 0xEFCDBA9823107645,
    0x23017654FEDCAB89, 0xAB89FEDC76542301, 0xEFCDBA9854761032, 0xCDEFBA9832105476,
    0x45673210FEDC98BA, 0x45673210BA98DCFE, 0xDCFE89AB76542301, 0x98BACDEF76542301,
    0x54760123FEDCAB89, 0xAB98FECD32016754, 0x67543201BA89EFDC, 0xEFDCBA8932016754,
    0x2301765498ABDCEF, 0xBA98EFCD10324567, 0x67543201DCFE89AB, 0x3210674598BACDEF,
    0x76541032CDFEBA89, 0x7654103289BAFECD, 0x45673210EFDC98AB, 0x45673210AB98DCEF,
    0xCDEFBA9867541023, 0x23105467BA89CDFE, 0xAB89FEDC10235467, 0xEFCDBA9810235467,
    0xCDFEBA8976540123, 0x89BAFECD76540123, 0x01327645FEDC89AB,
)


def action(left, current, right):
    which = (CHOOSE[current] >> (8 * right)) & 255
    return (CONTROL[which] >> (4 * left)) & 15


def sweep(w):
    """Synchronous update using only the thirty-five fixed permutations."""
    current, left, result, pos = w, 3, 0, 0
    while True:
        a = current & 15
        b = (current >> 4) & 15
        result |= action(left, a, b) << pos
        if not current:
            return result
        left = a
        current >>= 4
        pos += 4


def gate(g, a, b):
    if not 0 <= g < 16 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected a four-bit opcode and two one-bit inputs")
    return GATES[g] | (a << 14) | (b << 15)


def tick(c, x):
    return ((x << 1) | c) ^ (x | (x >> 1))


def rewrite(w):
    """A four-tick rewrite and comparison. Word bit zero is site two."""
    x = w << 1
    for c in (0, 1, 1, 1):
        x = tick(c, x)
    return x >> 1, x & 1


def undo(x):
    """Undo four shifts. No knowledge of the comparison result is needed."""
    x <<= 1
    for _ in range(4):
        y = 0
        for j in range(x.bit_length() - 1, -1, -1):
            change = int(bool((y >> j) & 6))
            old = ((x >> (j + 1)) & 1) ^ change
            y |= old << j
        x = y
    return x >> 1


def marked(w):
    return (w & 3) == 0 and (w & 12) != 0


def locked(w):
    return (w & 4095) in ZONE


def cells(x, n):
    return f"{x % (1 << n):0{n}b}"[::-1]


def cone(w, ticks, flip=None):
    """Run ordinary Rule 30 on a full finite cone, including intervening ticks.

    Yield the two-site reading and the suffix starting at site two.
    The row starts at -ticks and has blank space for all rightward growth.
    """
    x = int("".join(WALL[j % 7] for j in range(0, -ticks - 1, -1)), 2)
    x |= w << (ticks + 2)
    for t in range(ticks + 1):
        if flip is not None and flip[0] == t:
            x ^= 1 << (ticks + flip[1])
        yield (x >> ticks) & 3, x >> (ticks + 2)
        x = (x << 1) ^ (x | (x >> 1))


@dataclass(frozen=True)
class Replay:
    words: tuple
    first: int | None
    suspended: int | None

    @property
    def status(self):
        if self.first is not None:
            return f"first 01 at tick {self.first}"
        if self.suspended is not None:
            return f"silent forever, entered checked set at tick {self.suspended}"
        return "no hit in this simulation, later behavior unknown"


def replay(w, passes=60, flip=None):
    """The simulation limit is for display only and is absent from the seed."""
    if w < 0 or passes < 0:
        raise ValueError("the initial word and pass count must be nonnegative")
    if flip is not None and not (0 <= flip[0] <= 4 * passes and
                                 flip[0] % 4 == 0 and flip[1] >= 2):
        raise ValueError("the diagnostic requires a pass boundary and a site >= 2")
    words = []
    frozen = None
    for t, (probe, actual) in enumerate(cone(w, 4 * passes, flip)):
        if t % 4:
            assert probe != 2
            continue
        if t:
            w = predicted
        if flip is not None and t == flip[0]:
            frozen = None
            w ^= 1 << (flip[1] - 2)
        assert w == actual
        if t and hit:
            assert probe == 2 and frozen is None
            return Replay(tuple(words), t, None)
        assert probe == 0
        if frozen is not None:
            assert locked(w)
        if locked(w) and frozen is None:
            frozen = t
        words.append(w)
        predicted, hit = rewrite(w)
        assert (predicted, hit) == (sweep(w), marked(w))
        if w:
            assert predicted.bit_length() == w.bit_length() + 4
    return Replay(tuple(words), None, frozen)


def number(s):
    return int(s, 0)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", type=number, default=0x71A09)
    select = p.add_mutually_exclusive_group()
    select.add_argument("--switch", type=int, choices=(0, 1))
    select.add_argument("--gate", type=number, nargs=3, metavar=("OP", "A", "B"))
    p.add_argument("--passes", type=int, default=60)
    p.add_argument("--flip", type=int, nargs=2, metavar=("TICK", "SITE"))
    p.add_argument("--trace", action="store_true")
    args = p.parse_args()
    w = args.word
    if args.switch is not None:
        w = SWITCH[args.switch]
    if args.gate:
        w = gate(*args.gate)
    result = replay(w, args.passes, args.flip)
    if args.trace:
        print("tick | sites 2 to 9 | rightmost 1")
        for k, x in enumerate(result.words):
            print(f"{4*k:4d} | {cells(x,8)}     | {x.bit_length()+1 if x else '-'}")
    print(f"Input {w:#x}, {result.status}")
    print("Low bytes in hexadecimal, starting at site 2")
    for k in range(0, len(result.words), 15):
        print(" ".join(f"{x & 255:02x}" for x in result.words[k:k + 15]))


if __name__ == "__main__":
    main()
