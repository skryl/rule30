"""One physically long Rule 30 input from a small list of address tables.

Digits have radix 13 except for a final explicit radix. Addresses are
enumerated in increasing order. A finite-state generator reads the digits
in either direction, choosing one of four fixed fields per address.
The generator only fills the initial row. It never observes the evolution.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from math import prod

from . import balanced as b

OPS = "IABC"
# L and R refer to complete left and right subwords. The other letters
# are the four physical blocks. Order agrees with Logic.code in Lean.
CODE = {
    "AND": "ALACRBCLBRAII",
    "OR": "ALARBALAARAAB",
    "NAND": "BLACRBCLBRACI",
    "NOR": "BLARABCLABRBA",
}
SUFFIX = "CABB"


@dataclass(frozen=True)
class Tables:
    """Each table is indexed by the current state, then the given digit."""
    low_first: bool
    start: int
    output: str
    layers: tuple[tuple[tuple[int, ...], ...], ...]

    @property
    def bases(self):
        return tuple(len(level[0]) for level in self.layers)

    def __post_init__(self):
        n = len(self.output)
        if n == 0 or not 0 <= self.start < n or set(self.output)-set(OPS):
            raise ValueError("invalid state or output")
        for i, layer in enumerate(self.layers):
            if len(layer) != n or not layer[0]:
                raise ValueError("missing transitions")
            k = len(layer[0])
            if i+1 < len(self.layers) and k != 13:
                raise ValueError("expected a radix-13 layer")
            if any(len(row) != k or any(not 0 <= x < n for x in row) for row in layer):
                raise ValueError("invalid transitions")

    @property
    def size(self):
        return prod(self.bases)

    def at(self, index):
        if not 0 <= index < self.size:
            raise IndexError(index)
        digits = []
        for radix in reversed(self.bases):
            index, digit = divmod(index, radix)
            digits.append(digit)
        pairs = list(zip(self.layers, reversed(digits)))
        state = self.start
        for table, digit in (reversed(pairs) if self.low_first else pairs):
            state = table[state][digit]
        return self.output[state]

    def slots(self):
        for j in range(self.size):
            yield self.at(j)
        yield from SUFFIX

    def predict(self, backend="auto"):
        # Materialize literal binary fields, discard the tables, evolve once.
        program = b.Program(tuple((None, False, x) for x in self.slots()))
        return program.predict(set(), backend)

    def stream_check(self):
        # Polynomial workspace. This checks the action, skipping physical time.
        state = 2
        for op in self.slots():
            state = b.act(b.BLOCKS[op], state)[0]
        return int(state == 2)

    def dynamic_check(self):
        # A polynomial-time summary for most-significant-first tables only.
        if self.low_first:
            raise ValueError("prefix summaries require high-first tables")
        current = [tuple(b.act(b.BLOCKS[c], j)[0] for j in range(5)) for c in self.output]
        for table in reversed(self.layers):
            def after(path, j):
                for q in path:
                    j = current[q][j]
                return j
            current = [tuple(after(path, j) for j in range(5)) for path in table]
        return int(b.act("".join(b.BLOCKS[c] for c in SUFFIX), current[self.start][2])[0] == 2)


def high(inputs, layers, final):
    """Layers are in execution order, each a bus of (op, left, right) gates."""
    m = len(inputs)
    if not 0 <= final < m or any(x not in (0, 1) for x in inputs):
        raise ValueError("bad input or output")
    states = range(m+4)
    letter = lambda k: m+OPS.index(k)
    levels = []
    for layer in reversed(layers):
        if len(layer) != m:
            raise ValueError("unequal bus widths")
        rows = []
        for op, i, j in layer:
            if not (0 <= i < m and 0 <= j < m):
                raise ValueError("wire outside bus")
            rows.append(tuple(i if t == "L" else j if t == "R" else letter(t) for t in CODE[op]))
        rows.extend((letter(k),)+(letter("I"),)*12 for k in OPS)
        levels.append(tuple(rows))
    values = ["ACB" if x else "III" for x in inputs]+[k+"II" for k in OPS]
    levels.append(tuple(tuple(map(letter, values[i])) for i in states))
    return Tables(False, final, "I"*m+OPS, tuple(levels))


def low(expression, prefix, compact=False):
    """Prefix is a list of ('exists' or 'all', variable), outermost first.

    The final table contains the matrix program with no assignment loaded.
    For readable small replays compact uses the minimal padding to 1 mod 6.
    """
    script = list(b.commands(b.parse(expression), invert=False))
    idle = (None, False, "I")
    count = (1-len(script)) % 6 if compact else 5*len(script)+1
    seed = script+[idle]*count
    states = list(dict.fromkeys([(None, False, op) for op in OPS]+seed))
    numbers = {s: i for i, s in enumerate(states)}
    constant = lambda k: numbers[None, False, k]

    def tag(item, ctrl, name):
        key, invert, op = item
        if ctrl in OPS:
            return constant(ctrl)
        if key == name:
            return constant(op if ((ctrl == "R") ^ invert) else "I")
        return numbers[item]

    levels = []
    for quantifier, name in prefix:
        if not isinstance(name, str):
            raise ValueError("expected a variable name")
        layout = CODE[{"exists": "OR", "all": "AND"}[quantifier]]
        levels.append(tuple(tuple(tag(s, t, name) for t in layout) for s in states))
    levels.append((tuple(map(numbers.get, seed)),)*len(states))
    # Free variables default to false as in the Lean decoder.
    out = "".join(k if name is None or neg else "I" for name, neg, k in states)
    return Tables(True, constant("I"), out, tuple(levels))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("expression", help="Boolean matrix using atoms, 0, 1, ~, & and |")
    ap.add_argument("moves", nargs="*", help="e.g. all:x exists:y")
    ap.add_argument("--compact", action="store_true")
    ap.add_argument("--run", action="store_true", help="materialize the whole physical row")
    ap.add_argument("--stream", action="store_true", help="check the permutation product only")
    args = ap.parse_args()
    q = low(args.expression, [t.split(":", 1) for t in args.moves], args.compact)
    length = q.size+len(SUFFIX)
    print(len(q.output), "states,", q.bases, "address radices")
    print(length, "slots,", length*b.WIDTH+12, "patch cells,", length*b.TICKS+2, "ticks")
    if args.run:
        used, result = q.predict()
        print(used, "raw result", result)
    if args.stream:
        print("permutation check", q.stream_check())


if __name__ == "__main__":
    main()
