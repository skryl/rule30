"""One symbolic sweep per two-counter instruction.

Digits are 0 through 5. Labels are 6 + pc. A finite prefix suffices since
a signal propagates only to the right. The residue machine uses an
independent, scalar implementation of the same source instructions.
"""
import argparse

from research.two_ray.overview.two_ray import EXAMPLE, State, validate


def rows(table):
    """Compile each residue r < 6M to (A,B) for 6M*k+r -> A*k+B, or halt."""
    validate(table, State(0, 0, 0))
    size = len(table)
    lines = []
    for d in range(6):
        for op, *args in table:
            if op == "halt":
                lines.append(None)
                continue
            prime = 2 if op.endswith("X") else 3
            if op.startswith("inc"):
                a, low, target = 6*prime, d*prime, args[0]
            elif d % prime:
                a, low, target = 6, d, args[1]
            else:
                a, low, target = 6//prime, d//prime, args[0]
            lines.append((size*a, size*low+target))
    return tuple(lines)


def advance(lines, z):
    if not lines or z < 0:
        raise ValueError("expected nonempty table and nonnegative input")
    k, r = divmod(z, len(lines))
    line = lines[r]
    if line is None:
        return z
    a, b = line
    return a*k+b


def gate(mode, a, b, c):
    if mode == "twice":
        return 2*(b % 3)+a//3
    if mode == "triple":
        return 3*(b % 2)+a//2
    if mode == "half":
        return b//2+3*(c % 2)
    if mode == "third":
        return b//3+2*(c % 3)
    if mode == "stay":
        return b
    raise ValueError("invalid mode")


def select(table, q, digit):
    op, *args = table[q]
    if op == "incX":
        return args[0], "twice"
    if op == "incY":
        return args[0], "triple"
    if op == "decX":
        return (args[0], "half") if digit % 2 == 0 else (args[1], "stay")
    if op == "decY":
        return (args[0], "third") if digit % 3 == 0 else (args[1], "stay")
    return q, "stay"


def sweep(mode, digits):
    padded = (0, *digits, 0, 0)
    return tuple(gate(mode, *padded[i:i+3]) for i in range(len(digits)+1))


def initial(table, state):
    validate(table, state)
    word = (1,)
    for _ in range(state.x):
        word = sweep("twice", word)
    for _ in range(state.y):
        word = sweep("triple", word)
    return state.pc, word


def step(table, record):
    q, digits = record
    target, mode = select(table, q, digits[0])
    return target, sweep(mode, digits)


def emit(table, memory, letter):
    """One transition of Six.Signal.emit. Memory is None, pc, or (mode,a,b)."""
    if not 0 <= letter < 6+len(table):
        raise ValueError("invalid input letter")
    if letter >= 6:
        return letter-6, 0
    if memory is None:
        return None, 0
    if isinstance(memory, int):
        target, mode = select(table, memory, letter)
        return (mode, 0, letter), target+6
    mode, a, b = memory
    return (mode, b, letter), gate(mode, a, b, letter)


def turn(table, tape):
    """Process a prefix of the infinite tape. The length stays fixed."""
    memory = None
    out = []
    for letter in tape:
        memory, x = emit(table, memory, letter)
        out.append(x)
    return tuple(out)


def trace(table, state, steps):
    """Retain enough zero padding for every new digit and label through steps."""
    if steps < 0:
        raise ValueError("expected a nonnegative horizon")
    q, digits = initial(table, state)
    tape = (q+6, *digits)+(0,)*(2*steps)
    for k in range(steps+1):
        yield tape
        if k < steps:
            tape = turn(table, tape)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=2)
    parser.add_argument("y", type=int, nargs="?", default=1)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--grow", action="store_true", help="alternate INC X and INC Y forever")
    args = parser.parse_args()
    table = (("incX", 1), ("incY", 0)) if args.grow else EXAMPLE
    state = State(0, args.x, args.y)
    print("turn  signal (least significant digit first)")
    for k, tape in enumerate(trace(table, state, args.steps)):
        pc = tape[k]-6
        letters = " ".join(str(x) if x < 6 else f"q{x-6}" for x in tape[:2*k+args.x+args.y+2])
        print(f"{k:4}  {letters}    {table[pc][0]}")
        if table[pc][0] == "halt":
            break


if __name__ == "__main__":
    main()
