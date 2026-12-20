"""Direct Rule 30 replays of two short growing register banks.

A binary word of length four gives four XOR commands. A two-letter
program over I (identity), N (negate), L (load low), H (load high)
uses all four unary opcodes. These smaller clocks are separately
certified in Rule30.BobbinRelayBankDemo.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

OPERATIONS = {"I": "11100", "N": "01100", "L": "01101", "H": "11101"}


@dataclass(frozen=True)
class Demo:
    steps: str
    ports: tuple[int, ...]
    ticks: tuple[int, ...]

    @property
    def row(self) -> Row:
        data = ["0"] * (self.ports[-1] + 5)
        for i, letter in zip(self.ports, self.steps):
            data[i:i+5] = OPERATIONS[letter]
        return Row("".join(data))

    def expected(self) -> tuple[str, ...]:
        states = []
        for n in range(1, len(self.steps)+1):
            value = 0
            out = []
            for letter in self.steps[:n][::-1]:
                value = {"L": 0, "H": 1, "I": value, "N": 1-value}[letter]
                out.append(str(value))
            states.append("".join(out[::-1]))
        return tuple(states)


def layout(s: str) -> Demo:
    if len(s) == 4 and set(s) <= {"0", "1"}:
        return Demo(s.translate(str.maketrans("01", "IN")), (0, 11, 27, 56), (1, 7, 19, 57))
    if len(s) == 2 and set(s) <= set(OPERATIONS):
        return Demo(s, (0, 13), (3, 15))
    raise ValueError("choose four binary XOR commands or two of I N L H")


def trace(s: str, *, flip: tuple[int, int] | None = None,
          backend: str = "auto") -> tuple[str, tuple[str, ...]]:
    demo = layout(s)
    change = None
    if flip is not None:
        stage, address = flip
        if not 0 <= address <= stage < len(s)-1:
            raise ValueError("select an existing register and leave a later stage")
        t = demo.ticks[stage]
        change = (t, t+demo.ports[address])
    windows = [(t, t+j, 1)
               for i, t in enumerate(demo.ticks)
               for j in demo.ports[:i+1]]
    name, bits = sample(demo.row, windows, backend, flip=change)
    out = []
    at = 0
    for n, want in enumerate(demo.expected()):
        got = "".join(bits[at:at+n+1])
        at += n+1
        if flip is None or n <= flip[0]:
            assert got == want, (n, got, want)
        else:
            i = flip[1]
            assert got[i] != want[i] and got[i+1:] == want[i+1:], (n, got, want)
        out.append(got)
    return name, tuple(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program")
    parser.add_argument("--flip", type=int, nargs=2, metavar=("STAGE", "INDEX"),
                        help="flip one raw cell after the selected reading, zero-based")
    args = parser.parse_args()
    demo = layout(args.program)
    backend, states = trace(args.program, flip=tuple(args.flip) if args.flip else None)
    print(f"Rule 30 {backend}, commands {demo.steps}, initial row {demo.row.data}")
    for i, (t, state) in enumerate(zip(demo.ticks, states)):
        sites = [j+t for j in demo.ports[:i+1]]
        print(f"tick {t:2}, physical sites {sites}, bank {state}")


if __name__ == "__main__":
    main()
