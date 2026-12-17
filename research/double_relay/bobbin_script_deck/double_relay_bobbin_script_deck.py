"""Exact packed Track replay of the three-register script interpreter.

The table does not depend on the CM2 program. Initial data contains a copy
of its script in each bank. Both per-bit states are decoded from the
resulting binary words, independently of the program being simulated.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Builder, Result, advance, drain, reduce
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


# Numeric PC ordering from Rule30.DoubleRelayBobbinScriptProgram.
# A read branches to its first target on one. A decrement branches to
# its first target on a positive counter. Register numbers X,Y,Z are 1,2,3.
PROGRAM = (
    ("dec", 3, 1, 4),
    ("read", 2, 1), ("read", 3, 2), ("read", 0, 3),
    ("read", 17, 5), ("read", 9, 6), ("read", 10, 7),
    ("read", 11, 8), ("read", 12, 17),
    ("inc", 1, 14), ("inc", 2, 14),
    ("dec", 1, 14, 13), ("dec", 2, 14, 13),
    ("read", 14, 13), ("read", 16, 15), ("inc", 3, 14),
    ("rewind", 0), ("halt",),
)
OP = {"halt": 0, "incX": 1, "incY": 2, "decX": 3, "decY": 4}


def fork(grow):
    """Script.Fork.table. Both tables enter label 3 and count Y down."""
    tail = (("decY", 3, 0),)
    if grow:
        return (("incX", 0), ("incX", 2), ("incX", 0))+tail
    return (("halt",), ("halt",), ("decX", 1, 1))+tail


def tape(table):
    """Three unary fields per CM2 instruction, exactly as Script.emit."""
    validate(table, State(0, 0, 0))
    bits = []
    for op, *targets in table:
        for n in (OP[op], *(targets+[0, 0])[:2]):
            bits.extend([0]*n)
            bits.append(1)
    return tuple(bits)


def encode(bits):
    """Script.encode as a little-endian finite-difference transform."""
    word = 0
    for i, b in enumerate(reversed(bits)):
        if b not in (0, 1):
            raise ValueError("not a bit")
        word |= b << i
        word = (word ^ (word << 1)) & ((2 << i)-1)
    return tuple((word >> i) & 1 for i in range(len(bits)))


def decode(bits):
    """Repeated exclusive XOR. A consumed suffix has trailing low padding."""
    flags = list(bits)
    out = []
    for _ in range(len(flags)):
        q = 0
        for j, f in enumerate(flags):
            flags[j], q = q, q ^ f
        out.append(q)
    return tuple(out)


def rows(program=PROGRAM):
    """The complete 27 letters per label, including unreachable pairings."""
    def row(pc, part):
        op, *args = program[pc]
        axis = args[0] if op in ("inc", "dec") else None
        scan = op in ("dec", "read")
        mode = ("broadcast" if part >= 13 else "prefix" if scan else
                "halt" if op == "halt" else "localStep")
        item = part % 13
        mark = item == axis if axis else 4 <= item < 12 and item % 2 == 1
        flag = (part < 12 and mark) or part == 26

        def out(b):
            if op == "read":
                q = args[int(not b)]
            elif op == "dec":
                q = args[1+int(b)]
            else:
                q = args[-1] if args else pc
            if part < 12:
                if scan:
                    a = item
                    if axis is None and item >= 4:
                        a ^= b
                    elif axis is not None and mark and not b:
                        a = 0
                    return (27*pc+13+a,)
                if op == "rewind" and item >= 4:
                    return (27*q+(item & ~1)+((item >> 1) & 1),)
                return (27*q+item,)*(2 if op == "inc" and mark else 1)
            if part == 12:
                return (27*pc+25+int(b) if scan else 27*q+12,)
            if part < 25:
                a = item ^ b if axis is None and item >= 8 else item
                return (27*q+a,)
            return (27*q+12, 27*q+axis) if axis and b else (27*q+12,)

        return Row(mode, bool(flag), out(False), out(True))

    return tuple(row(q, i) for q in range(len(program)) for i in range(27))


def initial(layout, pc, counts, bits):
    """Script.Deck.input using shared subtrees for both powers and banks."""
    if len(counts) != 3 or min(counts) < 0 or not 0 <= pc < len(layout.table)//27:
        raise ValueError("bad script configuration")
    builder = Builder(layout.N)

    def block(place):
        return builder.join(builder.run(n) for n in (-place, 1, place-layout.width[place]))

    def letter(item, lead=False):
        return block(4+3*(27*pc+item)+lead)

    regs = []
    first = letter(1, True)
    for i, n in enumerate(counts, 1):
        chunk = letter(i)
        for _ in range(n):
            if i == 1:
                first = builder.join((first, chunk))
            chunk = builder.join((chunk, chunk))
        regs.append(chunk)
    flags = encode(bits)
    left = tuple(letter(4+3*f) for f in flags)
    right = tuple(letter(8+3*f) for f in flags)
    return builder.join((first, *regs[1:], *left, letter(12), *regs, *right, block(2)))


class Bank(NamedTuple):
    counts: tuple
    slots: tuple

    def __add__(self, other):
        return Bank(tuple(a+b for a, b in zip(self.counts, other.counts)),
                    self.slots+other.slots)


EMPTY = Bank((0, 0, 0, 0), ())


class Snapshot(NamedTuple):
    pc: int
    marker: int
    left: Bank
    right: Bank

    def check(self):
        if self.marker not in (12, 25, 26):
            raise ValueError("missing separator")
        if any(not 4 <= s < 8 for s in self.left.slots) or any(
                not 8 <= s < 12 for s in self.right.slots):
            raise ValueError("wrong script copy")
        if self.marker == 12:
            if tuple(s+4 for s in self.left.slots) != self.right.slots:
                raise ValueError("script mismatch")
            if self.left.counts[1:] != self.right.counts[1:]:
                raise ValueError("register copies disagree")
            if any(n == 0 or n & (n-1) for n in self.left.counts[1:]):
                raise ValueError("register is not a power of two")
        return self

    def state(self):
        if self.marker != 12:
            raise ValueError("pending broadcast")
        x, y, z = (n.bit_length()-1 for n in self.left.counts[1:])
        return State(z, x, y)

    def script(self, original=False):
        if self.marker != 12:
            raise ValueError("pending broadcast")
        return decode(tuple((s >> int(original)) & 1 for s in self.left.slots))


def read(layout, word):
    """Summarize both banks of the packed output by exact frame decoding."""
    def one(letter):
        pc, part = divmod(letter, 27)
        sep = part if part in (12, 25, 26) else -1
        item = part % 13
        value = (EMPTY if sep >= 0 else
                 Bank(tuple(int(i == item) for i in range(4)),
                      (item,) if item >= 4 else ()))
        return pc, part >= 13, sep, value, EMPTY

    def join(chunks):
        pc = checked = None
        marker = -1
        left = right = EMPTY
        for chunk in chunks:
            if chunk is None:
                continue
            q, held, sep, first, last = chunk
            if pc is not None and (pc, checked) != (q, held):
                raise ValueError("mixed phase or program label")
            pc, checked = q, held
            if marker < 0:
                left += first
            else:
                right += first
            if sep >= 0:
                if marker >= 0:
                    raise ValueError("duplicate separator")
                marker = sep
            right += last
        if pc is not None:
            return pc, checked, marker, left, right

    result = reduce(layout, word, None, one, join)
    if result is None:
        raise ValueError("no controller letters")
    pc, _, marker, left, right = result
    return Snapshot(pc, marker, left, right).check()


def run(layout, word, limit):
    """No controller or script commands are supplied after the initial load."""
    sweeps = commands = 0
    yield 0, Result(word, 0, 0), read(layout, word)
    for i in range(1, limit+1):
        word, ds, dc = advance(layout, word)
        sweeps += ds
        commands += dc
        if not word.blocks:
            word, ds, dc = drain(word)
            yield i, Result(word, sweeps+ds, commands+dc), None
            return
        yield i, Result(word, sweeps, commands), read(layout, word)


def replay(table, state, limit):
    validate(table, state)
    layout = Layout(rows())
    word = initial(layout, 0, (state.x, state.y, state.pc), tape(table))
    yield from run(layout, word, limit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--pc", type=int)
    parser.add_argument("--fork", choices=("stop", "grow"))
    parser.add_argument("--passes", type=int, default=64)
    args = parser.parse_args()
    table = fork(args.fork == "grow") if args.fork else EXAMPLE
    pc = (3 if args.fork else 0) if args.pc is None else args.pc
    for tick, result, snap in replay(table, State(pc, args.x, args.y), args.passes):
        if snap is None:
            caption = "empty"
        elif snap.pc == 0 and snap.marker == 12 and snap.script() == tape(table):
            caption = str(snap.state())
        else:
            continue
        print(tick, caption, "sweeps", result.sweeps, "CTS commands", result.commands)
