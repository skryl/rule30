"""Width-five Rule 30 pulses and a Boolean formula compiler.

Programs are written from left to right in physical order. Execution
starts on the right. Formula evaluation below follows the proved command
transitions. Only replay_gate runs a physical orbit directly.
"""
from itertools import product
import argparse

WORDS = (12, 16, 19, 24, 27)
BLOCK = dict(A=39168, B=194048, C=194304)
ACT = dict(A=(4, 1, 3, 2, 0), B=(3, 0, 4, 1, 2), C=(1, 0, 4, 3, 2))
FORWARD = (3, 0, 1, 4, 2)
BACK = (1, 2, 4, 0, 3)


def advance(x, ticks):
    """Right-moving frame. Site 0 is the low bit."""
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def replay_gate(op, state, extension=0, wait=1024):
    """Evolve one actual pulse. A shorter common return time fits this example."""
    if op not in BLOCK or not 0 <= state < 5 or not 0 <= extension < 32:
        raise ValueError("unknown command, state or five-bit extension")
    if wait < 14 or wait % 2 or advance(BLOCK[op] << 3, wait) != BLOCK[op] << 3:
        raise ValueError("expected an even return time of at least 14 ticks")
    pulse = WORDS[state] | (extension << 5)
    row = (BLOCK[op] | (pulse << (2 * wait))) << 3
    row = advance(row, wait)
    if row & 255:
        raise AssertionError("missing blank gap")
    return WORDS.index(advance(row, 4) & 31)


def exact_layout(program, max_width=4_000_000):
    """Return (offsets, input site, final sample tick). Stop before huge allocation."""
    slots, m, ticks = [], 3, 0
    for _ in program:
        if 17 + m > max_width.bit_length():
            raise OverflowError("the next pulse exceeds the width limit")
        wait = 1 << (17 + m)
        slots.append(m - 3)
        m += 2 * wait - 5
        ticks += wait
        if m + 7 > max_width:
            raise OverflowError("the pulse exceeds the width limit")
    return tuple(slots), m + 2, ticks + 4


def compile_formula(f, rev=False):
    """Variables are nonnegative integers. Tuples represent 'not' and 'and'."""
    if type(f) is bool:
        return tuple(("BBABBA" if rev else "ABABC") if f else "")
    if type(f) is int and f >= 0:
        word = "BCXXAXBXA" if rev else "ABXXABCXX"
        return tuple(f if letter == "X" else letter for letter in word)
    if isinstance(f, tuple) and len(f) == 2 and f[0] == "not":
        return compile_formula(True, rev) + compile_formula(f[1], not rev)
    if isinstance(f, tuple) and len(f) == 3 and f[0] == "and":
        def arm(i, q, back):
            return (q,) + compile_formula(f[i], back) + (q,)
        first, second = ((2, "A"), (1, "C")) if rev else ((1, "C"), (2, "A"))
        return tuple(item for back in (False, True) for side in (first, second)
                     for item in arm(*side, back))
    raise ValueError("unknown formula")


def instantiate(program, values):
    """Substitute a single physical command bit for each variable occurrence."""
    return "".join(("C" if values[q] else "B") if type(q) is int else q
                   for q in program)


def evaluate(program, state=0):
    for op in reversed(program):
        state = ACT[op][state]
    return state


def generated():
    """Breadth-first enumeration of all permutations of the five pulse words."""
    identity = tuple(range(5))
    seen = {identity: ""}
    queue = [identity]
    for p in queue:
        for op, action in ACT.items():
            new = tuple(action[i] for i in p)
            if new not in seen:
                seen[new] = op + seen[p]
                queue.append(new)
    return seen


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--replay", action="store_true", help="run all physical one-gate cases")
    args = ap.parse_args()
    if args.replay:
        for op in ACT:
            outputs = [replay_gate(op, state) for state in range(5)]
            print(op, "tick 1028, sites 1025..1029", outputs)
    print(len(generated()), "permutations")
    f = ("not", ("and", ("and", 0, 1), ("not", ("and", 2, 3))))
    p = compile_formula(f)
    print("Formula NOT ((x0 AND x1) AND NOT (x2 AND x3))")
    print(len(p), "commands with", sum(type(q) is int for q in p), "raw input sites")
    for x in product((0, 1), repeat=4):
        state = evaluate(instantiate(p, x))
        print("".join(map(str, x)), "->", WORDS[state] >> 4)


if __name__ == "__main__":
    main()
