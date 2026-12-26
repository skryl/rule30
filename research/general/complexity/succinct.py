"""Nested binary repetitions with direct cell queries and native WestEight replays."""
from __future__ import annotations

from dataclasses import dataclass, field
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_logic_latch as latch
from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_loop as loop
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True, slots=True)
class Lit:
    bits: str
    width: int = field(init=False)

    def __post_init__(self):
        object.__setattr__(self, "width", len(binary(self.bits)))


@dataclass(frozen=True, slots=True)
class Join:
    left: Word
    right: Word
    width: int = field(init=False)

    def __post_init__(self):
        object.__setattr__(self, "width", self.left.width + self.right.width)


@dataclass(frozen=True, slots=True)
class Copies:
    count: int
    block: Word
    width: int = field(init=False)

    def __post_init__(self):
        if type(self.count) is not int or self.count < 0:
            raise ValueError("invalid copy count")
        object.__setattr__(self, "width", self.count * self.block.width)


Word = Lit | Join | Copies


def bit(word: Word, i: int) -> int:
    """The nonnegative half-line, with a blank tail."""
    if i < 0:
        raise ValueError("negative eastern index")
    if i >= word.width:
        return 0
    while not isinstance(word, Lit):
        if isinstance(word, Join):
            if i < word.left.width:
                word = word.left
            else:
                i -= word.left.width
                word = word.right
        else:
            word = word.block
            i %= word.width  # in range, so the block cannot be empty
    return int(word.bits[i])


def prefix(word: Word, n: int) -> str:
    if n < 0:
        raise ValueError("negative prefix length")
    return "".join(str(bit(word, i)) for i in range(n))


def _number(n: int) -> str:
    digits = bin(n)[2:][::-1]
    return "1"*len(digits) + "0" + digits


def encode(word: Word) -> str:
    """The self-delimiting code in Rule30.SuccinctCode."""
    stack = [word]
    items = []
    while stack:
        node = stack.pop()
        if isinstance(node, Lit):
            items.extend(("00", _number(node.width), node.bits))
        elif isinstance(node, Join):
            items.append("01")
            stack.extend((node.right, node.left))
        else:
            items.extend(("10", _number(node.count)))
            stack.append(node.block)
    return "".join(items)


def decode(code: str) -> Word:
    """Reject truncated, noncanonical and trailing data. No expansion."""
    binary(code)
    pos = 0

    def number():
        nonlocal pos
        end = code.find("0", pos)
        length = end - pos
        pos = end + 1 + length
        if length <= 0 or pos > len(code) or (length > 1 and code[pos-1] == "0"):
            raise ValueError("invalid number")
        return int(code[end+1:pos][::-1], 2)

    # Pending frames are a copy count, a missing left child, or a saved left child.
    stack = []
    while True:
        tag = code[pos:pos+2]
        pos += 2
        if tag == "10":
            stack.append(number())
        elif tag == "01":
            stack.append(None)
        elif tag == "00":
            size = number()
            if pos + size > len(code):
                raise ValueError("truncated literal")
            node = Lit(code[pos:pos+size])
            pos += size
            while stack:
                frame = stack.pop()
                if frame is None:
                    stack.append(node)
                    break
                node = Copies(frame, node) if isinstance(frame, int) else Join(frame, node)
            else:
                if pos != len(code):
                    raise ValueError("trailing bits")
                return node
        else:
            raise ValueError("invalid or missing tag")


def operand(a: int, b: int, c: int, word: Word) -> Join:
    if any(i not in (0, 1) for i in (a, b, c)):
        raise ValueError("binary inputs required")
    return Join(Lit(format(58640+5*a+576*b+32*c, "021b")[::-1]), word)


@lru_cache(maxsize=1)
def west():
    return loop.compile_cycle((3, 4, 6), limit=1 << 18)[0]


def launch(word: Word, n: int) -> Row:
    """Materialize n eastern cells and the fixed western controller."""
    phase = west()
    return Row(phase.lead[::-1] + prefix(word, n), -len(phase.lead), phase.period)


class Visit(NamedTuple):
    a: int
    b: int
    c: int
    out: int


def windows(rounds: int):
    if rounds <= 0:
        raise ValueError("expected a positive round count")
    for k in range(rounds):
        t, p = 24*k+16, -3*k-2
        yield t, p, 7
        yield t+8, p-1, 1


def replay(word: Word, rounds: int, backend="auto"):
    """Check actual gate sites in one orbit. Theorem West.Mux.replay bounds n."""
    if backend not in ("auto", "avx2", "avx512") or not EXE.is_file():
        raise ValueError("build orbit_fast and choose a native backend")
    engine, cells = sample(launch(word, 21*rounds), windows(rounds), backend)
    if engine not in ("avx2", "avx512"):
        raise RuntimeError("native AVX runner required")
    visits = []
    for k in range(rounds):
        block, result = cells[2*k:2*k+2]
        v = Visit(int(block[0]), int(block[4]), int(block[6]), int(result))
        if v.out != (v.b if v.c else 1-v.a):
            raise ArithmeticError(("selector", k, v))
        visits.append(v)
    return engine, visits


def latch_input(u: int, v: int, d: int, e: int, word: Word) -> Join:
    """Four independent literals in the launch prefix of West.Latch.input."""
    if any(i not in (0, 1) for i in (u, v, d, e)):
        raise ValueError("binary latch inputs required")
    return Join(Lit(format(latch.inputs(u, v, d, e), "0180b")[::-1]), word)


def latch_row(word: Word, rounds: int, extra=0) -> Row:
    """Finite cone for rounds visits, including each following register bit."""
    if rounds <= 0 or extra < 0:
        raise ValueError("expected positive visits and nonnegative extra width")
    n = 180+112*max(0, rounds-2)+extra
    west = latch.logic.prefix(latch.LOAD, 15+144*rounds)[0]
    return Row(west[::-1]+prefix(word, n), -len(west))


def latch_windows(rounds: int):
    for k in range(rounds):
        t, p = 16+128*k, 1-16*k
        yield t, p, 1
        yield t+48, p-9, 12
        yield t+64, p-6, 1
        yield t+128, p-16, 1


def latch_replay(word: Word, rounds: int, backend="auto"):
    """Check register, two live inputs and feedback at every observed visit."""
    row = latch_row(word, rounds)
    if backend not in ("auto", "avx2", "avx512") or not EXE.is_file():
        raise ValueError("build orbit_fast and choose a native backend")
    engine, cells = sample(row, latch_windows(rounds), backend)
    if engine not in ("avx2", "avx512"):
        raise RuntimeError("native AVX runner required")
    visits = []
    for k in range(rounds):
        reg, bus, update, nxt = cells[4*k:4*k+4]
        v = Visit(int(reg), int(bus[8]), int(bus[11]), int(update))
        if bus[0] != reg or nxt != update or v.out != ((1-v.a) & (v.b | v.c)):
            raise ArithmeticError(("latch", k, v))
        visits.append(v)
    return engine, visits


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exponent", type=int, default=120)
    parser.add_argument("--rounds", type=int, default=128)
    parser.add_argument("--backend", choices=["auto", "avx2", "avx512"], default="auto")
    args = parser.parse_args()
    if args.exponent < 0:
        parser.error("negative exponent")
    encoded = encode(operand(1, 0, 1, Copies(1 << args.exponent, Lit("1001011"))))
    word = decode(encoded)
    engine, visits = replay(word, args.rounds, args.backend)
    print(f"{engine} code bits={len(encoded)} eastern cells={word.width} "
          f"loaded={21*args.rounds} selectors={len(visits)} ones={sum(v.out for v in visits)}")
