"""Nested population-indexed lookup on a finite Rule 30 board.

A shape such as (1, 1) means two successive two-way choices.
The input gives the root vote, then each child from left to right.
A leaf occupies two bits, its payload and a fresh operand for OR.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from math import prod

from research.general.grid_revisit import grid_revisit_majority_signed as signed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


@dataclass(frozen=True)
class Sample:
    path: tuple[int, ...]
    tick: int


@dataclass(frozen=True)
class Access:
    record: Sample
    selected: int
    combined: int
    carry: int


@dataclass(frozen=True)
class Tree:
    shape: tuple[int, ...]
    program: str
    wires: tuple[int | str, ...]
    origin: int
    schedule: tuple[Sample, ...]

    @property
    def inputs(self):
        return 3*len(self.schedule)-1

    def pins(self, j):
        if not 0 <= j < self.inputs:
            raise IndexError(j)
        return tuple(signed.pin(self.program, i)-self.origin
                     for i, arg in enumerate(self.wires) if arg == j)

    def install(self, data: str) -> Row:
        """Place each raw input, without computing counts or fetching table entries."""
        if len(binary(data)) != self.inputs:
            raise ValueError(f"expected {self.inputs} bits")
        bits = "".join(data[i] if isinstance(i, int) else i for i in self.wires)
        row = signed.layout(self.program).load(bits)
        return Row(row.data, row.start-self.origin)

    def observe(self, row: Row, *, backend="auto", flip_at=None):
        """Read from the schedule alone. flip_at is a previously measured access."""
        if flip_at is not None and flip_at not in self.schedule:
            raise ValueError("unknown sample")
        flip = None if flip_at is None else (flip_at.tick, 0)
        offsets = [(0, 0), (4, 4), (168, -78), (172, -74), (336, -156), (340, -152)]
        windows = ((m.tick+dt, site, 1) for m in self.schedule for dt, site in offsets)
        engine, raw = sample(row, windows, backend, flip=flip)
        for i, m in enumerate(self.schedule):
            d, mark, result, ready, active, low = map(int, raw[6*i:6*i+6])
            if (mark if flip_at is None else m == flip_at):
                if not ready or not active:
                    raise RuntimeError("missing follow-up")
                return engine, Access(m, d, result, 1-low)
            if (d, mark, result, ready, active, low) != (1, 0, 1, 0, 1, 0):
                raise RuntimeError("unexpected early response")
        raise RuntimeError("no marked access")


def plan(shape):
    """Compile opcodes, pin connections and candidate dates from the shape alone."""
    shape = tuple(shape)
    if any(not isinstance(m, int) or m < 0 for m in shape):
        raise ValueError("each address width must be a nonnegative integer")
    weights = [27*prod(13*m+1 for m in shape[j+1:])-1 for j in range(len(shape))]
    slots = []
    wires = []
    leaves = []

    def branch(path, n):
        if len(path) == len(shape):
            leaves.append((path, len(wires)))
            slots.append("WVAS")
            wires.extend((n, n+1, "1", "1"))
            return n+2
        m = shape[len(path)]
        g = weights[len(path)]

        def poll(op):
            for i in range(m):
                slots.append("W"+op*g)
                wires.append(n+i)
                wires.extend("0"*g)

        poll("O")
        j = n+m
        for i in range(m+1):
            j = branch((*path, i), j)
        poll("E")
        return j

    count = branch((), 0)
    if count != 3*len(leaves)-1:
        raise RuntimeError("inconsistent input count")
    first = leaves[0][1]
    origin = 78*(len(wires)-first-1)
    schedule = tuple(Sample(path, 201+168*d+78*(d-first)) for path, d in leaves)
    return Tree(shape, "".join(slots), tuple(wires), origin, schedule)


def reference(shape, data):
    """Independent path evaluator for checking the completed run."""
    at = 0
    path = []
    for depth, m in enumerate(shape):
        j = data[at:at+m].count("1")
        path.append(j)
        at += m+j*(3*prod(x+1 for x in shape[depth+1:])-1)
    return tuple(path), int(data[at]), int(data[at+1])


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("shape", nargs="?", default="1,1")
    ap.add_argument("data", nargs="?", default="10001011000")
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--flip", action="store_true")
    opt = ap.parse_args()
    tree = plan(int(m) for m in opt.shape.split(",") if m)
    row = tree.install(opt.data)
    engine, actual = tree.observe(row, backend=opt.backend)
    print("runner", engine, "instructions", len(tree.program), "sites", len(row.data))
    print("ordinary", actual)
    path, a, b = reference(tree.shape, opt.data)
    if actual.record.path != path or actual != Access(actual.record, a, a | b, a | b):
        raise RuntimeError("lookup mismatch")
    if opt.flip:
        _, trial = tree.observe(row, backend=opt.backend, flip_at=actual.record)
        print("diagnostic", trial)
        if trial != Access(actual.record, a, (1-a) | b, (1-a) | b):
            raise RuntimeError("diagnostic mismatch")


if __name__ == "__main__":
    main()
