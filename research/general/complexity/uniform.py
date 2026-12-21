"""Generate the finite control of a uniform NAND-tree compiler.

The generator supplies a witness. Lean verifies the witness by independently
checking the physical instruction semantics and the gate truth tables.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import product

from research import REPO_ROOT
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_finger import UPDATE


ID = tuple(range(5))
RELABEL = (0, 1, 3, 2, 4)
CYCLES = ((1, 2, 3, 4, 0), (4, 0, 1, 2, 3),
          (2, 4, 1, 0, 3), (3, 2, 0, 4, 1),
          (3, 2, 4, 1, 0), (4, 3, 1, 0, 2))
COMMUTATORS = ((5, 3), (3, 5), (4, 1), (1, 4), (2, 0), (0, 2))
ROOT = 88
BLOCK = 18


def compose(first, second):
    """Execute first, then second."""
    return tuple(second[i] for i in first)


def physical(g):
    return compose(compose(RELABEL, g), RELABEL)


@cache
def modes():
    # A mode performs the requested cycle on a true subtree, followed
    # in both cases by a trailing permutation. Only the fourth child
    # has to inherit the parent's trailing permutation.
    queue = [(q, ID) for q in range(6)]
    transitions = []
    for q, tail in queue:
        u, v = COMMUTATORS[q ^ 1]
        suffix = compose(CYCLES[q], tail)
        last = (v ^ 1, suffix)
        if last not in queue:
            queue.append(last)
        transitions.append((u, v, u ^ 1, queue.index(last)))
    return tuple((physical(tail), physical(compose(CYCLES[q], tail)),
                  transitions[i], queue.index((q ^ 1, compose(CYCLES[q], tail))))
                 for i, (q, tail) in enumerate(queue))


@cache
def words():
    """Shortest number of variable copies among words of exactly BLOCK commands."""
    level = {(ID, ID): ""}
    for _ in range(BLOCK):
        table = {}
        for (low, high), w in level.items():
            for digit, a, b in (("0", 0, 0), ("1", 1, 1), ("X", 0, 1)):
                dst = compose(low, UPDATE[a]), compose(high, UPDATE[b])
                candidate = w + digit
                if dst not in table or candidate.count("X") < table[dst].count("X"):
                    table[dst] = candidate
        level = table
    if len(level) != 120**2:
        raise ValueError("incomplete permutation-pair library")
    return level


def verify():
    states = modes()
    if len(states) != 90 or states[ROOT][0][2] == 2 or states[ROOT][1][2] != 2:
        raise ValueError("root condition")
    commands = words()
    for m, (low, high, directions, dual) in enumerate(states):
        if states[dual][:2] != (high, low):
            raise ValueError(("dual", m))
        for a, b in product(range(2), repeat=2):
            end = ID
            for index, bit in zip(directions, (a, b, a, b)):
                end = compose(end, states[index][bit])
            if end != states[m][int(not (a and b))]:
                raise ValueError(("gate", m, a, b))
        for b in range(2):
            end = ID
            for c in commands[low, high].replace("X", str(b)):
                end = compose(end, UPDATE[int(c)])
            if end != states[m][b]:
                raise ValueError(("word", m, b))


def packed(values):
    return sum(int(x) << (3*j) for j, x in enumerate(values))


def data():
    result = []
    for low, high, (u, v, w, z), dual in modes():
        digits = words()[low, high].replace('X', '2')
        word = int(digits[::-1], 4)
        result.append(f"  ⟨0x{word:09x}, 0x{packed(low):04x}, 0x{packed(high):04x}, "
                      f"{u},{v},{w},{z},{dual}⟩")
    return ",\n".join(result)


def check_data():
    src = (REPO_ROOT / "Rule30" / "ComplexityUniformData.lean").read_text()
    if "#[\n"+data()+"\n]" not in src:
        raise RuntimeError("the compiler table and Lean witness disagree")


def amount(depth):
    if depth < 0:
        raise ValueError("negative depth")
    return BLOCK << (2*depth)


def ticks(depth):
    return 12 + finger.TICKS*amount(depth)


def path(depth, k):
    """Return (leaf number, mode, offset) without constructing the tree."""
    if not 0 <= k < amount(depth):
        raise IndexError(k)
    route, offset = divmod(k, BLOCK)
    m, i = ROOT, 0
    for j in reversed(range(depth)):
        digit = (route >> (2*j)) & 3
        m = modes()[m][2][digit]
        i = 2*i + (digit & 1)
    return i, m, offset


def at_command(depth, k, leaf):
    """leaf(i) returns (pin, flip). Preserve the original pin symbolically."""
    i, m, offset = path(depth, k)
    pin, flip = leaf(i)
    if flip:
        m = modes()[m][3]
    digit = words()[modes()[m][:2]][offset]
    return pin if digit == 'X' else int(digit)


def wire(depth, j, leaf):
    """Read one position from the western end of the centered light cone."""
    if not 0 <= j <= 2*ticks(depth):
        raise IndexError(j)
    k = finger.WIDTH*amount(depth) - 1 - j
    if k < 0:
        return int(finger.START[36+k]) if k >= -36 else 0
    i, r = divmod(k, finger.WIDTH)
    if r == finger.PIN:
        return at_command(depth, i, leaf)
    return int(finger.BLOCKS[0][r])


def alternating(machine, start, steps):
    """Resolve one NAND leaf of a padded alternating machine, without any data.

    Supply query(state) returning 0, 1 or a symbolic pin, existential(state,b),
    next(state,b,choice), and finish(state) returning a Boolean.
    """
    if steps < 0:
        raise ValueError("negative step count")

    def leaf(i):
        if not 0 <= i < (1 << (4*steps)):
            raise IndexError(i)
        state = start
        for depth in reversed(range(steps)):
            nibble = (i >> (4*depth)) & 15
            b = nibble >> 3
            if not nibble & 4:
                return machine.query(state), not b
            selector = 2 if machine.existential(state, b) else 1
            state = machine.next(state, b, bool(nibble & selector))
        return int(machine.finish(state)), False
    return leaf


def command_word(bits, flip=""):
    if not bits or (len(bits) & (len(bits)-1)) or set(bits)-set("01"):
        raise ValueError("expected a power of two binary digits")
    flip = flip or "0"*len(bits)
    if len(flip) != len(bits) or set(flip)-set("01"):
        raise ValueError("expected one flip bit per leaf")
    d = len(bits).bit_length()-1

    def leaf(i):
        return int(bits[i]), int(flip[i])

    return "".join(str(at_command(d, i, leaf)) for i in range(amount(d)))


def centered(commands):
    """Materialize only the 2t+1 cells in the output light cone."""
    t = 12 + finger.TICKS*len(commands)
    if not commands:
        raise ValueError("expected nonempty command sequence")
    return Row(finger.install(commands).data.ljust(2*t+1, "0"), -t)


def run(commands, backend="auto"):
    start = centered(commands)
    engine, [answer] = sample(start, [(-start.start, 0, 1)], backend)
    return engine, int(answer)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="leaves in left-to-right order, e.g. 0101")
    parser.add_argument("--flip", default="", help="leaf negation mask")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--lookup", type=int, help="query one initial position only")
    parser.add_argument("--check", action="store_true", help="verify the Lean witness table")
    args = parser.parse_args()
    if args.check:
        verify()
        check_data()
    d = len(args.bits).bit_length()-1
    if not args.bits or len(args.bits) != (1 << d) or set(args.bits)-set("01"):
        parser.error("expected a power of two binary digits")
    flips = args.flip or "0"*len(args.bits)
    if len(flips) != len(args.bits) or set(flips)-set("01"):
        parser.error("expected one flip bit per leaf")
    print("depth", d, "commands", amount(d), "cells", 2*ticks(d)+1, "ticks", ticks(d))
    if args.lookup is not None:
        if not 0 <= args.lookup <= 2*ticks(d):
            parser.error("lookup outside light cone")
        port = wire(d, args.lookup, lambda i: (f"x[{i}]", int(flips[i])))
        print("index", args.lookup, "source", port)
    else:
        engine, result = run(command_word(args.bits, flips), args.backend)
        print(engine, "center", result)


if __name__ == "__main__":
    main()
