"""Print the first low after counting weighted Boolean formulas on one orbit."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_weight as weight
from research.general.complexity import positive
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Program:
    terms: tuple[tuple[tuple[str | int, ...], int, tuple[str | int, ...]], ...]

    @property
    def capacity(self):
        return sum(n for _, n, _ in self.terms)

    @property
    def commands(self):
        return sum(len(p)+len(q) for p, _, q in self.terms)

    @property
    def width(self):
        return 8948+9586*self.commands+12940*self.capacity

    def window(self, k):
        if not 0 <= k <= self.capacity:
            raise ValueError("invalid sample index")
        tick = 202+6780*self.commands+9144*self.capacity+12*k
        return tick, tick-(301+9586*self.commands+12940*self.capacity), 1

    def opcodes(self, values):
        def read(p):
            bit = values[p] if isinstance(p, str) else p
            if bit not in (False, True):
                raise ValueError(f"expected Boolean value for {p}")
            return str(int(bit))

        for forward, n, backward in self.terms:
            yield from map(read, forward)
            for _ in range(n):
                yield "+2"
            yield from map(read, backward)
        yield "?"

    def row(self, values):
        """Assign only physical pin cells. Never run a formula in the loader."""
        return weight.install(self.opcodes(values))

    def replay(self, values, *, backend="auto"):
        points = [self.window(i) for i in range(self.capacity+1)]
        engine, data = sample(self.row(values), points, backend)
        raw = "".join(data)
        return engine, raw[:raw.index("0")+1]


def compile_terms(terms):
    """Compile pairs (expression, nonnegative unary weight)."""
    records = []
    for expression, n in terms:
        if not isinstance(n, int) or n < 0:
            raise ValueError("weights must be nonnegative integers")
        tree = positive.parse(expression)
        records.append((tuple(positive.emit(tree, 0, True)), n,
                        tuple(positive.emit(tree, 1, True))))
    return Program(tuple(records))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    terms = args.term or (("~x", 2), ("~y", 3))
    values = args.bit or (("x", 0), ("y", 1))
    program = compile_terms((s, int(w)) for s, w in terms)
    engine, data = program.replay({x: int(b) for x, b in values}, backend=args.backend)
    print(engine, "initial cells", program.width, "last requested tick", program.window(program.capacity)[0])
    print("samples through first low", data, "weighted sum", len(data)-1)


if __name__ == "__main__":
    main()
