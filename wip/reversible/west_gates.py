"""Find 14-pulse gates with a cleared workspace. Requires z3-solver.

Solutions need not equal the particular valid choices checked in Lean.
"""

from z3 import BitVec, BitVecVal, Concat, Extract, LShR, SolverFor, sat


def find():
    solver = SolverFor("QF_BV")
    controls = [BitVec(f"p{i}", 2) for i in range(14)]
    ends = []
    for word in (4, 1, 16388, 16385):
        x = BitVecVal(word, 15)
        for p in controls:
            z = Concat(x, p)
            x = Extract(14, 0, z ^ (LShR(z, 1) | LShR(z, 2)))
        ends.append(x)
    for g in range(16):
        solver.push()
        for i, y in enumerate(ends):
            solver.add(y == (((g >> i) & 1) << 14))
        if solver.check() != sat:
            raise RuntimeError(f"no program found for gate {g}")
        model = solver.model()
        yield g, "".join(str(model[p].as_long()) for p in controls)
        solver.pop()


if __name__ == "__main__":
    for gate, code in find():
        print(gate, code)
