"""Binary address tables for literal Rule 30 command sequences.

Increasing address order, regardless of the bit order inside one address.
The table generator only supplies inputs, before any Rule 30 update.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import chain

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_alarm as alarm
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from . import addressed, matrix

OCTET = {"I": "11101110", "A": "11100010", "B": "11101000", "C": "01101010"}


@dataclass(frozen=True)
class Bits:
    """A layered binary branching program, starting in state zero."""
    low_first: bool
    layers: tuple[tuple[tuple[int, int], ...], ...]
    output: tuple[int, ...]

    def __post_init__(self):
        if not self.output or set(self.output)-{0, 1}:
            raise ValueError("expected output bits")
        bound = len(self.output)
        for layer in reversed(self.layers):
            if not layer or any(len(row) != 2 or any(not 0 <= i < bound for i in row)
                                for row in layer):
                raise ValueError("invalid binary table")
            bound = len(layer)

    @property
    def size(self):
        return 1 << len(self.layers)

    def at(self, j):
        if not 0 <= j < self.size:
            raise IndexError(j)
        s = 0
        for i, layer in enumerate(self.layers):
            pos = i if self.low_first else len(self.layers)-1-i
            s = layer[s][(j >> pos) & 1]
        return self.output[s]

    def stream(self):
        return (self.at(j) for j in range(self.size))

    def product(self):
        state = 2
        for c in self.stream():
            state = finger.UPDATE[c][state]
        return state

    def dynamic(self):
        """Compute all five products of each prefix in polynomial time."""
        if self.low_first:
            raise ValueError("expected high-first tables")
        paths = [finger.UPDATE[c] for c in self.output]
        for layer in reversed(self.layers):
            paths = [tuple(paths[b][s] for s in paths[a]) for a, b in layer]
        return paths[0][2]

    def timed(self, backend="auto"):
        return matrix.run(chain(self.stream(), [0]), backend)

    def watch(self, backend="auto"):
        panel = alarm.layout(self.size)
        return panel.watch("".join(map(str, self.stream())), backend=backend)


def compile_table(source):
    """Split the digit tables into bits, padding invalid digits with I.

    Reachable states keep the original state (or a persistent invalid flag),
    the partially read digit, and the three-bit index within an octet.
    """
    low = source.low_first
    order = list(zip(source.bases, source.layers))+[(8, None)]
    states = [(source.start, 0, 0)]
    layers = []
    for radix, table in (reversed(order) if low else order):
        width = (radix-1).bit_length()

        def advance(s, d, pos):
            if table is None:
                return s, 0, d
            if s is None or d >= radix:
                return None, 0, pos
            return table[s][d], 0, pos

        if not width:
            states = [advance(*x) for x in states]
        for i in range(width):
            following = {}
            rows = []
            for s, d, pos in states:
                pair = []
                for b in (0, 1):
                    u = d | (b << i) if low else 2*d+b
                    entry = (s, u, pos) if i+1 < width else advance(s, u, pos)
                    pair.append(following.setdefault(entry, len(following)))
                rows.append(tuple(pair))
            layers.append(tuple(rows))
            states = list(following)
    output = tuple(int(OCTET["I" if s is None else source.output[s]][pos])
                   for s, _, pos in states)
    return Bits(low, tuple(layers), output)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("matrix", help="Boolean formula over names, 0, 1, ~, & and |")
    parser.add_argument("moves", nargs="*", help="e.g. all:x exists:y")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--watch", action="store_true")
    parser.add_argument("--stream", action="store_true")
    args = parser.parse_args()
    m = compile_table(addressed.low(args.matrix, [s.split(":", 1) for s in args.moves],
                                    args.compact))
    print(len(m.layers), "address bits,", sum(map(len, m.layers)), "transition pairs")
    print(m.size, "commands,", 36+finger.WIDTH*(1+m.size), "timed patch cells,",
          12+finger.TICKS*(1+m.size), "ticks")
    if args.stream:
        print("product starting at 2 ends at", m.product())
    if args.run:
        print("engine, tick, site, answer", m.timed())
    if args.watch:
        print("engine, first match at sites 0 through 14", m.watch())


if __name__ == "__main__":
    main()
