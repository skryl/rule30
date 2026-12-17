"""Compile a cyclic tag table into the five-residue Bobbin FIFO."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, State, load, scan, send, steer
from research.general.rule30.rule30 import Program, binary


@dataclass(frozen=True)
class Compiler:
    program: Program
    key: tuple[tuple[int, ...], ...]
    aligned: frozenset[tuple[int, int]]

    def encode(self, phase, tape):
        size = len(self.key)
        return tuple(r for i, b in enumerate(binary(tape)) if b == "1"
                     for r in self.key[(phase+i) % size])

    def validate(self):
        n = len(self.program.rules)
        if len(self.key) != n or any(not xs or any(r not in range(5) for r in xs)
                                     for xs in self.key):
            raise ValueError("a nonempty residue code is needed at each phase")
        if not self.aligned or any(j not in range(n) or q not in range(5)
                                   for j, q in self.aligned):
            raise ValueError("invalid alignment")
        for j, q in self.aligned:
            for i, (rule, code) in enumerate(zip(self.program.rules, self.key)):
                result = send(q, code)
                if ((j+len(rule)) % n, result.write) not in self.aligned:
                    raise ValueError(("unmatched tail", i, j, q))
                if self.encode(j, rule) != result.ones:
                    raise ValueError(("unmatched appendant", i, j, q))
        return self

    def state(self, phase, tape):
        tail = (phase+len(tape)) % len(self.key)
        q = min((q for j, q in self.aligned if j == tail), default=None)
        if q is None:
            raise ValueError("unaligned initial tail")
        return State(q, self.encode(phase, tape))

    def compile(self, tape, phase=0):
        q, ones = self.validate().state(phase, tape)
        return steer(q, ones)


def rotating(program, basis):
    m = len(basis)
    codes = tuple(tuple((q+d) % 5 for d in xs) for q in range(5) for xs in basis)
    return Compiler(program, codes, frozenset((m*q, q) for q in range(5))).validate()


def marks(n, *high):
    return "".join("1" if j in high else "0" for j in range(n))


TEN = rotating(Program((
    marks(10, 0), marks(12, 2), marks(10, 4), marks(12, 6, 8), marks(10, 2),
    marks(20, 4, 6, 10), marks(2), marks(10, 0, 4), marks(10, 1), marks(20, 4, 12),
)), ((0,), (2, 3)))


def replay(tape, commands=40, compiler=TEN):
    """Compare the literal Bobbin run after every source command."""
    u = compiler.compile(tape)
    raw = load(u)
    t = 0

    def consume():
        nonlocal t, raw
        if not raw:
            raise AssertionError("premature exhaustion")
        raw = raw[1:]+(SOURCE.rules[t % 5] if raw[0] == "1" else "")
        t += 1

    for _ in range(10*len(u)+1):
        consume()
    for n, (i, w) in enumerate(compiler.program.states(tape, commands)):
        current = scan(t, raw)
        if ((i+len(w)) % len(compiler.key), current.write) not in compiler.aligned:
            raise AssertionError(("tail", n, i, current))
        if compiler.encode(i, w) != current.ones:
            raise AssertionError(("residues", n, i, current))
        yield n, t, w, current
        if not w:
            if "1" in raw:
                raise AssertionError("unconsumed active residue")
            return
        if n < commands and w[0] == "1":
            for _ in compiler.key[i]:
                while raw and raw[0] == "0":
                    consume()
                consume()


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("tape", nargs="?", default=marks(14, 8))
    cli.add_argument("--commands", type=int, default=90)
    args = cli.parse_args()
    print("X/Y bits", TEN.compile(args.tape))
    for k, t, w, state in replay(args.tape, args.commands):
        print(f"{k:5} Bobbin {t:6} source {w or 'empty'} tail {state.write} residues {state.ones}")
