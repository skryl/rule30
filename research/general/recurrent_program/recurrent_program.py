"""Compile a finite control tape and replay its gates on one Rule 30 cone.

The default spacing uses the shortest proved duration of 40 turns per
instruction. The archive theorem uses a much slower spacing. Its first
wait alone has more than 1,800 binary digits.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.recurrent.recurrent import DOCK, LEFT, _evolve
from research.general.rule30.rule30 import Row, binary


BASE = 0xaeab9338e3a667b9c9fa0190dda37d429e943e99e304b330e43a6004de1d7eea
CODE = {"00": 2721, "01": 280326, "10": 384591, "11": 858}
CLOCK = CODE["01"]


def _ground(n):
    """n bits immediately left of coordinate zero, ordered outwards."""
    return (DOCK[::-1] + LEFT * (n // len(LEFT) + 1))[:n]


def _prepend(q, tail):
    """Invert a turn on the left until it agrees with the fixed tape.

    The 26-bit inverse state determines the next earlier bit. Once
    this whole state and all earlier target bits agree with the fixed
    tape the infinite remainder is already correct.
    """
    if q == CLOCK and not tail:
        return ""
    ground = _ground(len(tail)+len(LEFT)+320)
    state = q
    out = list(f"{q:019b}")
    end = 19
    for i in range(len(ground)-19):
        bit = ord(tail[i] if i < len(tail) else ground[i]) & 1
        bit ^= _evolve(state << 1, 13) & 1
        state = ((state << 1) | bit) & ((1 << 26)-1)
        out.append(str(bit))
        if out[-1] != ground[i+19]:
            end = i+20
        if i >= len(tail) and i+20 >= end+26:
            return "".join(out[:end])
    raise AssertionError("failed to synchronize the program prefix")


def _validate(program):
    if any(q not in CODE for q in program):
        raise ValueError("every instruction must be a pair of binary digits")


@lru_cache(maxsize=16)
def _left(program):
    _validate(program)
    tail = ""
    for letter in reversed(program):
        for _ in range(39):
            tail = _prepend(CLOCK, tail)
        tail = _prepend(CODE[letter], tail)
    for _ in range(32):
        tail = _prepend(CLOCK, tail)
    # Align the physical start of the patch to the same period phase.
    size = 272 + max(0, (len(tail)-272+12237)//12238) * 12238
    return (tail + _ground(size)[len(tail):])[::-1]


def seed(program, a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("both inputs must be bits")
    tape = _left(tuple(program))
    data = BASE | (a << 21) | (b << 32)
    return Row(tape + f"{data:0256b}"[::-1], -len(tape), LEFT)


def parity_program(bits):
    """Copy on zero and invert on one."""
    return ["10" if b == "1" else "01" for b in binary(bits)]


def reference(program, a, b, count):
    _validate(program)
    g = 1-(a & b)
    for i in range(count):
        q = program[i] if i < len(program) else "01"
        yield q, g
        g = int(q[g])


@dataclass(frozen=True)
class Gate:
    i: int
    tick: int
    site: int
    choice: str
    inputs: tuple[int, int, int]
    output: int


def replay(row, count, edit=None):
    """Read all choices and gate values using ordinary one-tick updates."""
    if count < 1 or (edit is not None and not 0 <= edit < count):
        raise ValueError("need a positive count and an edit within the run")
    last = 32+40*(count-1)
    lo, hi = -13-19*last, 77+7*last
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    z = _evolve(z, 416)
    for i in range(count):
        n = 32+40*i
        j = -19*n-lo
        q = "".join(str((z >> (j-k)) & 1) for k in (13, 11))
        z = _evolve(z, 3)
        triple = tuple((z >> (j+k)) & 1 for k in (68, 69, 70))
        z = _evolve(z, 1)
        if i == edit:
            z ^= 1 << (j+68)
        yield Gate(i, 420+520*i, -120-240*i, q, triple, (z >> (j+68)) & 1)
        z = _evolve(z, 516)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="the two raw inputs")
    parser.add_argument("program", nargs="*", help="pairs of bits in issue order")
    parser.add_argument("--extra", type=int, default=2)
    parser.add_argument("--edit", type=int, help="flip just this gate output")
    args = parser.parse_args()
    if len(args.bits) != 2 or set(args.bits) - {"0", "1"}:
        parser.error("expected two binary digits")
    row = seed(args.program, *map(int, args.bits))
    print(" i    tick    site   choice   ABC   gate")
    for z in replay(row, len(args.program)+args.extra, args.edit):
        print(f"{z.i:2} {z.tick:7} {z.site:7}       {z.choice}   "
              f"{''.join(map(str, z.inputs))}      {z.output}")
