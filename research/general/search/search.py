"""Bounded synthesis of a shared input code for cyclic tag head traces."""
import argparse
from dataclasses import asdict, dataclass
import json

import z3

from research.general.rule30.rule30 import Program, Row, binary, words


@dataclass(frozen=True)
class Code:
    """Blocks run from site zero leftwards. Both tails run outwards."""
    zero: str
    one: str
    end: str
    left: str
    right: str
    halt: str = "01"

    def __post_init__(self):
        if not (len(self.zero) == len(self.one) == len(self.end) >= 2):
            raise ValueError("need three blocks of equal width >= 2")
        if not binary(self.halt):
            raise ValueError("empty detector")
        if not binary(self.left) or not binary(self.right):
            raise ValueError("empty period")
        for block in (self.zero, self.one, self.end):
            binary(block)
        if len({self.zero, self.one, self.end}) != 3:
            raise ValueError("indistinguishable blocks")

    def encode(self, word: str):
        bits = "".join(self.one if b == "1" else self.zero for b in binary(word))
        bits += self.end
        return Row(bits[::-1], 1 - len(bits), self.left, self.right)


def target(program: Program, word: str, steps: int, stride: int):
    return {stride * j: tape[:1] for j, (_, tape) in enumerate(program.states(word, steps))}


def counterexample(program, code, bound, steps, stride):
    """Independent scalar replay. At each clock read the head, at every tick test halt."""
    for word in words(bound):
        goal = target(program, word, steps, stride)
        for t, cells in enumerate(code.encode(word).cone(1 - len(code.halt), 0, max(goal))):
            observed = "" if "".join(map(str, cells)) == code.halt else str(cells[-1])
            if (t in goal and observed != goal[t]) or (t not in goal and observed == ""):
                return dict(word=word, time=t, expected=goal.get(t, "active"), observed=observed)
    return None


def synthesize(program, bound, steps, width, stride, period, timeout=5000, detector=3):
    """One tuple of unknown blocks for all inputs. Timeouts stay unknown."""
    if min(bound, steps) < 0 or min(period, stride, timeout, detector) < 1 or width < 2:
        raise ValueError("invalid bounds")
    solver = z3.SolverFor("QF_BV")
    solver.set(timeout=timeout)
    blocks = {key: z3.BitVec(key, width) for key in ("0", "1", "")}
    left, right = (z3.BitVec(name, period) for name in ("left", "right"))
    halt = z3.BitVec("halt", detector)
    solver.add(z3.Distinct(*blocks.values()))

    def bit(block, j):
        return z3.Extract(j, j, block)

    for word in words(bound):
        goal = target(program, word, steps, stride)
        horizon = max(goal)
        data = [blocks[b] for b in word] + [blocks[""]]

        def initial(i):
            if i > 0:
                return bit(right, (i - 1) % period)
            j, k = divmod(-i, width)
            if j < len(data):
                return bit(data[j], k)
            return bit(left, (-i - len(data) * width) % period)

        # Bit index increases with physical coordinate. Invalid edge cells
        # cannot reach either observed site before the horizon.
        origin = horizon + detector - 1
        cells = [initial(i) for i in range(horizon, -origin - 1, -1)]
        row = cells[0] if len(cells) == 1 else z3.Concat(*cells)
        for t in range(horizon + 1):
            head = bit(row, origin)
            fired = z3.Extract(origin, horizon, row) == halt
            solver.add(fired == (goal.get(t) == ""))
            if goal.get(t):
                solver.add(head == int(goal[t]))
            row = (row << 1) ^ (row | z3.LShR(row, 1))

    result = solver.check()
    if result == z3.unknown:
        return dict(status="unknown", reason=solver.reason_unknown())
    if result == z3.unsat:
        return dict(status="unsat")
    model = solver.model()

    def extract(block):
        value = model.eval(block, model_completion=True).as_long()
        return format(value, f"0{block.size()}b")[::-1]

    code = Code(*(extract(b) for b in (*blocks.values(), left, right, halt)))
    failure = counterexample(program, code, bound, steps, stride)
    if failure:
        raise RuntimeError(f"model failed scalar replay: {failure}")
    return dict(status="sat", code=asdict(code),
                extended_failure=counterexample(program, code, bound+1, steps+1, stride))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="11,", help="comma separated, empty appendant allowed")
    for flag, value in dict(bound=2, steps=2, width=4, stride=4, period=3, detector=3, timeout=5000).items():
        parser.add_argument("--"+flag, type=int, default=value)
    params = vars(parser.parse_args())
    rules = params.pop("rules").split(",")
    print(json.dumps(dict(rules=rules, **params, **synthesize(Program(tuple(rules)), **params)), indent=2))
