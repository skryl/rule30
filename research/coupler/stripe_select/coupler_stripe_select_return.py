"""Recover an older written bit after two constant commands, then use it again."""

from argparse import ArgumentParser
from typing import NamedTuple
from research.coupler.stripe_select.coupler_stripe_select import block, word
from research.coupler.stripe_select.coupler_stripe_select_code import inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Put(NamedTuple):
    p: int
    q: int
    fresh: int = 1
    delay: int = 64


class Recall(NamedTuple):
    p: int
    first: int = 64
    second: int = 64


def build(z, i, op):
    if op.delay < 64 or op.delay % 64 or op.fresh not in (0, 1):
        raise ValueError("invalid delay or mode")
    receiver = block((op.p, op.q), op.fresh)
    return inverse(z | (receiver << i), i+11, op.delay), i+2*op.delay


def prepare(program):
    """The initial address is never consulted here. The final spare bit is zero."""
    z, i = 0, 1
    for op in reversed(program):
        if isinstance(op, Recall):
            if op.p not in (0, 1):
                raise ValueError("invalid stored value")
            i -= 1
            if z >> i:
                raise AssertionError("last bit must be zero")
            # The two possible signals drive the same boundary for four ticks.
            # Backsolve the lower tape using either signal, then discard it.
            marker = 526
            for _ in range(4):
                marker ^= (marker >> 1) | (marker >> 2)
            z = inverse(z | (marker << i), i+10, 4) % (1 << i)
            z, i = build(z, i, Put(0, 0, 0, op.second))
            z, i = build(z, i, Put(op.p, op.p, 1-op.p, op.first))
        elif isinstance(op, Put):
            z, i = build(z, i, op)
        else:
            raise TypeError("expected Put or Recall")
    return word(z, i)


def replay(program, b, backend="auto", tail=""):
    """Check the writes, both constant commands and each physical restart."""
    if b not in (0, 1) or set(tail)-{"0", "1"}:
        raise ValueError("binary address and tail required")
    tape = prepare(program)
    row = Row(tape+str(int(b))+"1"+tail)
    t, j, windows, expected = 0, len(tape), [], []
    for op in program:
        if isinstance(op, Recall):
            t += op.first
            j -= 2*op.first
            a = op.p ^ b
            windows.append((t, j+t, 7))
            expected.append(f"11{a}{a}0{1-a}{1-a}")
            t += op.second
            j -= 2*op.second
            windows.append((t, j+t, 10))
            expected.append(f"0111000{1-a}{1-a}1")
            for dt, wall in enumerate(("01", "10", "11", "00")):
                windows.append((t+dt, j+t+dt, 2))
                expected.append(wall)
            t += 4
            b = 1-a
            windows.append((t, j+t, 3))
            expected.append(f"0{b}1")
            j += 1
        else:
            t += op.delay
            j -= 2*op.delay
            u, v = op.p ^ b, op.q ^ (1-b)
            b = (op.p if b else op.q) ^ op.fresh
            windows.append((t, j+t, 7))
            expected.append(f"{b}1{u}{u}0{v}{v}")
    if not windows:
        raise ValueError("empty program")
    engine, frames = sample(row, windows, backend)
    for point, frame, target in zip(windows, frames, expected, strict=True):
        if frame != target:
            raise AssertionError((point, frame, target))
    if j != 1:
        raise AssertionError("wrong end of tape")
    return engine, t, tuple(frames)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--copies", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.copies < 1:
        parser.error("positive copy count required")
    program = [Recall(1)]*args.copies+[Put(0, 0)]
    for b in (0, 1):
        engine, t, frames = replay(program, b, args.backend)
        print(f"{engine}  input {b}  tick {t-64}: {frames[-2][1:]}  "
              f"tick {t}: {frames[-1]}")


if __name__ == "__main__":
    main()
