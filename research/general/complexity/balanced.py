"""A five-state branching program with fixed-width, fixed-time raw slots.

A slot is either constant or controlled by a single bit. Each input row
is the concatenation of 20,440-bit fields and the same 12-bit starter.
The ordinary orbit supplies one raw answer. The separate table interpreter
is only a test oracle and has no role in generating the initial pattern.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.quint_formula import parse, PAIR
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

TILES = tuple(f"{bits:0{width}b}"[::-1] for bits, width in (
    (0x3E28, 14), (0xF8BA8, 20), (0x3E2F18BA8, 34),
    (0xF8BC62F18BA8, 48), (0x3E2F18BC62F18BA8, 62)))
START = f"{2884:012b}"[::-1]
X = "222212112222212121212112"
Y = "212312044121112212112" + X + X
FIELD = {k: "".join(TILES[int(i)] for i in word) for k, word in (("X", X), ("Y", Y))}
BLOCKS = {
    "I": "XXXXXXXXXXYXYXYXYXYX",
    "A": "XXYXXXXYXXXYYXYXXXXX",
    "B": "XXYXXYXXXYXXYXXXXYXX",
    "C": "YXXXYXXYXXXXYXXYXXXX",
}
RAW = {k: "".join(FIELD[g] for g in w) for k, w in BLOCKS.items()}
WIDTH, TICKS = 20440, 14724
# a, a inverse, b, b inverse, c, c inverse
CYCLES = ("ACB", "CABB", "BCAB", "BAC", "AACB", "CBA")
PERM = {"X": (1, 2, 3, 4, 0), "Y": (2, 1, 3, 0, 4)}
GAIN = {"X": (42, 42, 41, 42, 41), "Y": (122, 122, 119, 121, 119)}


def act(word, initial=2):
    i, delay = initial, 0
    for g in word:
        delay += GAIN[g][i]
        i = PERM[g][i]
    return i, delay


def commands(f, cycle=0, invert=True):
    """Translate a syntax tree without access to an assignment."""
    if f[0] == "neg":
        yield from commands(f[1], cycle, not invert)
        return
    if f[0] == "atom":
        for op in CYCLES[cycle]:
            yield f[1], invert, op
        return
    if f[0] == "both":
        x, y = PAIR[cycle ^ invert]
        for child, c in ((f[1], x), (f[2], y), (f[1], x ^ 1), (f[2], y ^ 1)):
            yield from commands(child, c, False)
    elif f[0] != "zero":
        raise ValueError("invalid formula")
    if invert:
        for op in CYCLES[cycle]:
            yield None, False, op


@dataclass(frozen=True)
class Program:
    slots: tuple[tuple[str | None, bool, str], ...]

    @property
    def cells(self):
        return 12+WIDTH*len(self.slots)

    @property
    def tick(self):
        return 2+TICKS*len(self.slots)

    @property
    def site(self):
        return self.tick+1-self.cells

    def row(self, high):
        """Load from two constant alternatives per variable occurrence."""
        fields = (RAW[op] if name is None or ((name in high) ^ inv) else RAW["I"]
                  for name, inv, op in self.slots)
        return Row((START+"".join(fields))[::-1], 1-self.cells)

    def predict(self, high, backend="auto"):
        used, out = sample(self.row(high), [(self.tick, self.site, 1)], backend)
        return used, int(out[0])

    def oracle(self, high):
        word = "".join(BLOCKS[op if name is None or ((name in high) ^ inv) else "I"]
                       for name, inv, op in self.slots)
        final, pulses = act(word)
        if 12*pulses+2 != self.tick:
            raise AssertionError("unbalanced clock")
        return int(final == 2)


def compile_formula(expression):
    return Program(tuple(commands(parse(expression))))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("expression", help="variables, 0, 1, ~, &, |")
    parser.add_argument("--high", nargs="*", default=[])
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--size", action="store_true", help="print layout only")
    args = parser.parse_args()
    p = compile_formula(args.expression)
    print(len(p.slots), "slots", p.cells, "cells", "tick", p.tick, "site", p.site)
    if args.size:
        return
    used, result = p.predict(set(args.high), args.backend)
    print(used, "raw output", result)
    if result != p.oracle(set(args.high)):
        raise AssertionError("unexpected orbit result")


if __name__ == "__main__":
    main()
