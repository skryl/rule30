"""Inverse scan samples on Rule 30 right-moving rays.

Sequences run from the right boundary toward the left.
Ray zero is the low bit in a packed integer.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

COLD, WARM, HOT = range(3)
NEXT = ((COLD, HOT), (HOT, COLD), (HOT, WARM))
END = (1, 1, 0, 1, 1, 1, 1, 1, 1)


def pack(word):
    return sum(int(b) << i for i, b in enumerate(word))


def bits(value, width):
    return tuple((value >> i) & 1 for i in range(width))


def text(word):
    return "".join(map(str, word))


def push(value):
    return value ^ ((value << 1) | (value << 2))


def direct(value, width, ticks):
    """Literal forward Rule 30 restricted to a closed prefix of rays."""
    mask = (1 << width) - 1
    for _ in range(ticks):
        value = push(value) & mask
    return value & mask


def scan(word, state=COLD):
    out = []
    for b in word:
        state = NEXT[state][b]
        out.append(int(state == HOT))
    return tuple(out), state


def passes(word, count):
    for _ in range(count):
        word, _ = scan(word)
    return word


def primitive(w):
    """Smallest repeating block by the prefix-function algorithm."""
    if not w:
        raise ValueError("The period must be nonempty.")
    link = [0] * len(w)
    for i in range(1, len(w)):
        k = link[i - 1]
        while k and w[i] != w[k]:
            k = link[k - 1]
        link[i] = k + int(w[k] == w[i])
    n = len(w) - link[-1]
    return w if len(w) % n else w[:n]


@dataclass(frozen=True)
class Tail:
    prefix: tuple
    period: tuple

    def read(self, width):
        n = max(0, width - len(self.prefix))
        p = len(self.period)
        return self.prefix[:width] + self.period * (n // p) + self.period[: n % p]

    def next(self):
        """Loop detection on the three possible incoming scan states."""
        head, q = scan(self.prefix)
        seen, ext = {}, []
        while q not in seen:
            seen[q] = len(ext)
            out, q = scan(self.period, q)
            ext.extend(out)
        cut = seen[q]
        head = list(head) + ext[:cut]
        loop = primitive(tuple(ext[cut:]))
        while head and head[-1] == loop[-1]:
            head.pop()
            loop = loop[-1:] + loop[:-1]
        return Tail(tuple(head), loop)


SINGLE = Tail((1,), (0,))


def trajectory(start, length):
    x = start
    yield x
    for _ in range(length):
        x = x.next()
        yield x


def adder(a, b, width, carry=0):
    if not (0 <= a < 1 << width and 0 <= b < 1 << width and carry in (0, 1)):
        raise ValueError("Inputs must fit the word and carry widths.")
    word = [1 - carry]
    for u, v in zip(bits(a, width), bits(b, width)):
        word.extend((1 - u, 1 - u, v, 1 - u, v, v))
    return tuple(word) + END


def decode(word, width):
    return pack(word[3 + 6 * k] for k in range(width + 1))


def find_trigger(x, y):
    p = len(x.period)
    if len(y.period) != 2 * p:
        raise ValueError("The period must double at this scan.")
    lo = max(len(x.prefix), len(y.prefix) + 2)
    hi = lo + 4 * p
    raw = x.read(hi + p + 2)
    states = [COLD]
    for bit in raw:
        states.append(NEXT[states[-1]][bit])
    for j in range(lo, hi):
        if raw[j : j + 2] == (1, 0) and (states[j], states[j + p]) == (WARM, HOT):
            return j
    raise AssertionError("No switching site in the proved four-period window.")


@dataclass(frozen=True)
class Circuit:
    seed: int
    old: tuple
    new: tuple
    sites: tuple
    depth: int
    stride: int
    output: tuple


def compile_ops(cmds, doubling=0, sparse=True):
    """Compile P, S, X into hold, set and flip on an ordinary finite row."""
    if not cmds or set(cmds) - set("PSX") or doubling < 0:
        raise ValueError("Use a nonempty string over PSX and a nonnegative rank.")
    x = SINGLE
    depth = 0
    while True:
        y = x.next()
        if len(y.period) == 2 * len(x.period):
            if doubling == 0:
                break
            doubling -= 1
        depth += 1
        x = y
    j, p = find_trigger(x, y), len(x.period)
    stride = 2 * p * (depth // p + 1 if sparse else 1)
    sites = tuple(j + stride * k for k in range(len(cmds)))
    width = sites[-1] + 2 + 2 * depth
    old = list(x.read(width))
    out, prev = [], 0
    for op, i in zip(cmds, sites):
        assert old[i : i + 2] == [1, 0]
        old[i : i + 2] = {"P": [1, 0], "S": [0, 0], "X": [1, 1]}[op]
        prev = {"P": prev, "S": 1, "X": 1 - prev}[op]
        out.append(prev)
    seed = pack(old)
    for _ in range(depth):
        seed = push(seed)
    seed &= (1 << width) - 1
    old, new = tuple(old), scan(old)[0]
    assert passes(bits(seed, width), depth) == old
    assert tuple(new[i + 1] for i in sites) == tuple(out)
    return Circuit(seed, old, new, sites, depth, stride, tuple(out))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--add", nargs=2, metavar=("A", "B"))
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    parser.add_argument("--direct", action="store_true",
                        help="Run all forward ticks for a one-bit addition.")
    parser.add_argument("--program", help="Instruction letters P, S, X")
    parser.add_argument("--rank", type=int, default=0)
    parser.add_argument("--passes", type=int, default=20)
    args = parser.parse_args()
    if args.add:
        a, b = args.add
        n = len(a)
        if n != len(b) or not n or set(a + b) - set("01"):
            parser.error("Use equal-width binary integers.")
        w = adder(int(a, 2), int(b, 2), n, args.carry)
        y, _ = scan(w)
        print("Raw input", text(w))
        print("Raw output", text(y))
        print("Sum", format(decode(y, n), f"0{n + 1}b"))
        print(f"Read at tick 2^{len(w)} - 1")
        if args.direct:
            if n != 1:
                parser.error("Use width one with --direct.")
            ticks = (1 << len(w)) - 1
            assert direct(pack(w), len(w), ticks) == pack(y)
            print(f"Matched all {len(w)} rays after {ticks} ordinary ticks.")
        return
    if args.program:
        c = compile_ops(args.program, args.rank)
        print("Seed in ray order", text(bits(c.seed, c.seed.bit_length())))
        print("Control sites", *c.sites)
        print("Prefix results", text(c.output))
        print(f"Read at ticks 2^{len(c.old)} - {c.depth}"
              f" and 2^{len(c.old) + 1} - {c.depth + 1}")
        return
    print("pass  onset  least period  repeated word (up to 64 bits)")
    for r, s in enumerate(trajectory(SINGLE, args.passes)):
        print(f"{r:4d} {len(s.prefix):6d} {len(s.period):13d}  {text(s.period[:64])}")


if __name__ == "__main__":
    main()
