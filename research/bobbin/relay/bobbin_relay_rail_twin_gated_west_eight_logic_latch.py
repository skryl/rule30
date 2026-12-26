"""Replay the WestEight three-state register and autonomous nonlinear control.

The western program is fixed for a latch launch. At each cycle two live
eastern pins contribute a new disjunction. The register value, the pins
and all future words come from a single Rule 30 launch.
"""

import argparse
from functools import lru_cache
from itertools import product

from . import bobbin_relay_rail_twin_gated_west_eight_command as cmd
from . import bobbin_relay_rail_twin_gated_west_eight_logic as logic

TOGGLE = (3, 6)
RESET = (1, 2, 3, 8, 3, 6)
FRONT = (2, 7, 2, 0, 0, 2)
BACK = TOGGLE * 5
CYCLE = FRONT + BACK
LOAD = TOGGLE + CYCLE[:-2]
MASK = (1 << 17) - 1


@lru_cache(maxsize=4096)
def _next(op, word):
    return frozenset(cmd.transfer(op, word | (tail << 17)) & MASK
                     for tail in range(128))


def successors(words, program):
    """Permit seven independent high cells on every turn."""
    for op in program:
        words = frozenset(y for x in words for y in _next(op, x))
    return words


def closure(seed):
    words = frozenset([seed])
    while True:
        extended = words | successors(words, TOGGLE*2)
        if words == extended:
            return words
        words = extended


@lru_cache(maxsize=1)
def register():
    """Three invariant sets of 17-bit prefixes, in order A, B, C."""
    return tuple(closure(p) for p in (101619, 62398, 7958))


def action(w):
    return (1-(w & 1)) & int(bool(w & 0x900))


def certificates():
    a, b, c = register()
    for i, (source, target) in enumerate(((a, a), (b, c), (c, b))):
        if (successors(source, TOGGLE) != target
                or {v & 255 for v in source} != {(243, 190, 22)[i]}):
            raise ArithmeticError("register exchange")
    for x, words in enumerate((c, b)):
        if not successors(words, RESET) <= c:
            raise ArithmeticError("register reset")
        data = successors(words, FRONT)
        if {v & 1 for v in data} != {x}:
            raise ArithmeticError("contact")
    all_inputs = successors(b | c, FRONT)
    for y, target in enumerate((c, b)):
        group = {w for w in all_inputs if action(w) == y}
        early = successors(group, TOGGLE)
        if not group or {bit(w, 5) for w in early} != {y}:
            raise ArithmeticError("early answer")
        if not successors(group, BACK) <= target:
            raise ArithmeticError("relay")
    return tuple(map(len, (a, b, c, all_inputs)))


def bit(w, i):
    return (w >> i) & 1


def start(x, d, tail=0):
    return (63166 if x else 65302) + (d << 20) + (tail << 54)


def inputs(u, v, d, e, tail=0):
    return 35464939778 + 4*u + 16*v + (d << 17) + (e << 32) + (tail << 180)


def triples(words, offset=0):
    _, b, c = register()
    out = []
    for t in range(offset, len(words)-16, 16):
        x = bit(words[t], 3)
        if words[t] & MASK not in (b if x else c):
            raise ArithmeticError(("unexpected mark", t))
        data = words[t+6]
        a, d = bit(data, 8), bit(data, 11)
        y = action(data)
        if data & 1 != x or bit(words[t+8], 5) != y:
            raise ArithmeticError(("decision", t))
        if words[t+16] & MASK not in (b if y else c):
            raise ArithmeticError(("restore", t))
        out.append((x, a, d))
    return out


def direct(x, d, tail=0, backend="auto"):
    name, w = logic.replay(CYCLE, start(x, d, tail), 16, backend)
    if triples(w) != [(x, 0, d)]:
        raise ArithmeticError("independent pins")
    return name, bit(w[-1], 3)


def chain(u, v, d, e, tail=0, backend="auto"):
    name, w = logic.replay(LOAD, inputs(u, v, d, e, tail), 34, backend)
    x = u & v
    y = (1-x) & d
    z = (1-y) & e
    p, q = triples(w, 2)
    if p != (x, (1-x) & d, x & d) or q[0] != y or (q[1] | q[2]) != e:
        raise ArithmeticError("generated operand")
    if tuple(bit(w[t], 3) for t in (2, 18, 34)) != (x, y, z):
        raise ArithmeticError("register chain")
    return name, (x, y, z)


def script(u, v, operands, tail=0, backend="auto"):
    code = TOGGLE + sum((RESET if d else TOGGLE*3 for d in operands), ())
    name, w = cmd.replay(code, 2306 + 4*u + 16*v + (tail << 17), 16, backend)
    x = u & v
    if bit(w[1], 3) != x or bit(w[2], 3) != x:
        raise ArithmeticError("initial product")
    states = [x]
    for k, d in enumerate(operands):
        y = 1-(x | d)
        t = 6*k+2
        if bit(w[t+2], 3) != y or bit(w[t+6], 3) != y:
            raise ArithmeticError(("script", k))
        states.append(y)
        x = y
    return name, states


def distant(backend="auto"):
    """A site 1165 places east changes one gate, then its returned answer."""
    runs = []
    for d in (0, 1):
        word = 805041854 + (d << 1165)
        name, w = logic.replay(CYCLE, word, 16*48, backend)
        seq = triples(w)
        if seq[-2:] != [(0, 1-d, 0), (1-d, 0, 1)] or bit(w[-1], 3) != d:
            raise ArithmeticError(("distant return", d))
        runs.append(seq)
    if runs[0][:-2] != runs[1][:-2]:
        raise ArithmeticError("earlier signal")
    return name, tuple(seq[-2:] for seq in runs)


def distant_pair(backend="auto"):
    """Independent distant operands appear on consecutive operations."""
    observations = []
    results = []
    for d, e in product(range(2), repeat=2):
        word = 805041854 + (d << 1079) + (e << 1084)
        name, w = logic.replay(CYCLE, word, 16*48, backend)
        seq = triples(w)
        operands = tuple((x, a | b) for x, a, b in seq[-2:])
        if operands != ((0, 1-d), (1-d, 1-e)):
            raise ArithmeticError(("distant pair", d, e))
        value = d & (1-e)
        if (bit(w[-9], 5), bit(w[-1], 3)) != (value, value):
            raise ArithmeticError(("returned pair", d, e))
        observations.append(seq[:-2])
        results.append(value)
    if any(prefix != observations[0] for prefix in observations[1:]):
        raise ArithmeticError("earlier pair signal")
    return name, tuple(results)


def check(deep=False, backend="auto"):
    print("register and front sizes", certificates())
    for x, d in product(range(2), repeat=2):
        direct(x, d, 201, backend)
    for u, v, d, e in product(range(2), repeat=4):
        chain(u, v, d, e, 517, backend)
    print("all four signed and sixteen positive assignments")
    operands = tuple((k*k+3*k+2) % 11 < 4 for k in range(32 if deep else 10))
    name, states = script(1, 1, operands, 123, backend)
    print(name, "script markers", "".join(map(str, states)))
    if deep:
        print("site 1165", distant(backend))
        print("sites 1079 and 1084", distant_pair(backend))
    n = 128 if deep else 8
    name, w = logic.replay(CYCLE, 41918, 16*n, backend)
    seen = triples(w)
    if len(set(seen[:5])) != 5:
        raise ArithmeticError("five visits")
    print(name, n, "cycles", len(set(seen)), "triples", seen[:5],
          "high outputs", sum(p[0] for p in seen), "width", w[-1].bit_length())


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--deep", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    check(args.deep, args.backend)


if __name__ == "__main__":
    main()
