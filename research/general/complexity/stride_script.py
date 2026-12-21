"""Compile and replay a finite drive for two moving Rule 30 cells.

A command list is encoded once. The three sites per command in the start
can depend on earlier commands. The continuation to the east is arbitrary.
"""

from argparse import ArgumentParser
from collections.abc import Iterable

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def guarded(commands: Iterable[int]):
    """Recover the first row from prescribed three-site boundary words."""
    word = list(commands)
    if any(q not in (1, 2, 3, 4, 5, 7) for q in word):
        raise ValueError("every letter must shield the next turn")
    b, c, d = [sum((q >> k & 1) << t for t, q in enumerate(word)) for k in range(3)]
    a = 0
    out = 0
    for i in range(3*len(word)):
        out |= (b & 1) << i
        # Only the low part of each column will reach the specified stream.
        e = (b >> 1) ^ ((a | b) & ~(c ^ d))
        a, b, c, d = b, c, d, e
    return out


def letters(d: str):
    if set(d) - set("01"):
        raise ValueError("commands must be binary")
    return [7 if q == "1" else 3 if j % 2 else 1 for j, q in enumerate(d)]


def install(d, v, *, east="0"):
    if v not in (0, 1):
        raise ValueError("one bit of initial state required")
    x = guarded(letters(d))*4 + 1 + 2*v
    w = 3*len(d)+2
    return Row(f"{x:0{w}b}", 1-w, "0010", east)


def replay(d, v, *, east="0", backend="auto"):
    """Compare the orbit with each command and the evolving stored bit."""
    row = install(d, v, east=east)
    probes = [(2*t, -t-4, 5) for t in range(len(d)+1)]
    engine, raw = sample(row, probes, backend)
    registers = []
    code = letters(d)
    for t, s in enumerate(raw):
        x = int(s, 2)
        if (x & 3) != (v if t % 2 else 1+2*v):
            raise ValueError(f"wrong stored bit on turn {t}")
        registers.append(v)
        if t < len(d):
            if x >> 2 != code[t]:
                raise ValueError(f"wrong command on turn {t}")
            v ^= int(d[t])
    return engine, registers


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="10010011100011110101")
    parser.add_argument("--east", default="0")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for v in range(2):
        engine, history = replay(args.bits, v, east=args.east, backend=args.backend)
        print(engine, "initial", v, "register", "".join(map(str, history)))


if __name__ == "__main__":
    main()
