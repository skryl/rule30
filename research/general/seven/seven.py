"""Compile Boolean formulas with seven-state, two-command Rule 30 packets.

The encoder assigns constants, raw input bits and their complements.
Every 112 ticks after completion the answer appears 49 sites farther
left. replay() evolves an exact physical cone for the smaller layouts.
"""
from functools import lru_cache
from itertools import product
import argparse

from research.general.routing.routing import A7
from research.general.rule30.rule30 import Row

RING = format(0x1a714a826a348f5b9eeb33102bb7b77531b0525aff7111c4ec9aa9cbf84a0feee1fd37a6d276ea6230841d187240d5f0732130c2bcbabb53d32488621254e775853abaf68a6191b23be4976676930699f9d6bafef344be69124abed3e193b7862a6c2a67cfe9bd9f9e407824f46bdda7e41f5ae652fe169ad30ef89f92c2be4a29a4f744df39a0901b2, "01099b")[::-1]
DOCK = format(0x9857e0a0bab8063a6bab8c2a5cd82e8c337573b76db50fe0d, "0196b")[::-1]
INV = (23, 17, 21, 11, 15, 9, 22, 16, 19, 5, 13, 3, 20, 10, 18, 4, 7, 1, 14, 8, 12, 2, 6, 0)
LEFT = (7, 6, 9, 7, 11, 6, 1, 0, 3, 1, 5, 0, 3, 1, 1, 0, 4, 2, 2, 0, 0, 1, 2, 3)
RIGHT = (3, 5, 10, 4, 8, 2, 2, 4, 4, 10, 2, 8, 0, 14, 5, 12, 0, 9, 10, 16, 3, 13, 1, 7)
CODES = (0x121ca7, 0x26237, 0xe6237, 0x50b5f, 0x16457, 0xd6457, 0x27636, 0x84af6, 0x175092, 0x1a7289, 0x1269af, 0x1a18ef, 0xd593b, 0x36cba, 0x1b3289, 0x4051f, 0x610bb, 0x8c75d, 0x79dc9, 0x86237, 0x49345, 0x6e562, 0x2d09d, 0xae562)
PAIRS = ("6401235", "5610324")


def ground(length):
    """Prefix immediately to the left of the seven-state packet."""
    if not length:
        return ""
    return (RING * (length // len(RING) + 1) + DOCK)[-length:]


def _inverse(word, pair):
    result = 0
    for i in range(8):
        bit = ((word >> i) & 1) ^ bool(pair)
        pair = ((pair & 1) << 1) | bit
        result |= bit << i
    return (pair << 8) | result


TABLE = tuple(_inverse(i & 255, i >> 8) for i in range(1024))


@lru_cache(maxsize=2)
def _boundary(b):
    c = A7.commands[b]
    x = int(c.prefix[::-1], 2)
    turns = []
    for _ in range(c.ticks):
        turns.append(x & 3)
        x ^= (x >> 1) | (x >> 2)
    return turns[::-1]


def _load(b, row, width):
    """Invert each step, scanning the desired left tape from right to left."""
    data = bytearray(row.to_bytes((width + 7) // 8, "little"))
    table = TABLE
    for pair in _boundary(b):
        for i, byte in enumerate(data):
            action = table[(pair << 8) | byte]
            pair = action >> 8
            data[i] = action & 255
    x = int.from_bytes(data, "little") & ((1 << width) - 1)
    suffix = A7.commands[b].prefix
    return (x << len(suffix)) | int(suffix, 2), width + len(suffix)


def compile_formula(f, goal=0):
    """Integers are variable indices. Use ('not', f) and ('and', f, g).

    An entry (None, c) always issues slot c. An entry (i, c) issues c
    when variable i is set, or the identity on a zero.
    """
    if type(f) is bool:
        return ((None, CODES[goal]),) if f else ()
    if type(f) is int and f >= 0:
        return ((f, CODES[goal]),)
    if isinstance(f, tuple) and len(f) == 2 and f[0] == "not":
        return ((None, CODES[goal]),) + compile_formula(f[1], INV[goal])
    if isinstance(f, tuple) and len(f) == 3 and f[0] == "and":
        a, b = LEFT[goal], RIGHT[goal]
        return (compile_formula(f[1], a) + compile_formula(f[2], b) +
                compile_formula(f[1], INV[a]) + compile_formula(f[2], INV[b]))
    raise ValueError("unknown formula")


def span(program):
    n = 0
    for _ in program:
        n = 8*n + 2 if n else 1
    return n


def sample(program, returns=0):
    n = span(program)
    return 672*n + 112*returns, 5 - 294*n - 49*returns


def evaluate(program, values, state=0):
    """Apply the certified permutations. No physical time loop here."""
    for variable, code in program:
        if variable is None or values[variable]:
            for i in range(42):
                state = int(PAIRS[(code >> i) & 1][state])
    return state


def commands(program, values):
    out = []
    for variable, code in program:
        if out:
            out.extend([0] * (7*len(out) + 42))
        chosen = code if variable is None or values[variable] else 0
        out.extend((chosen >> i) & 1 for i in range(42))
    return out


def seed(program, values, state=0, max_slots=10):
    """Produce the finite physical patch on the recurring background."""
    n = span(program)
    if n > max_slots:
        raise OverflowError(f"{n} slots exceeds the requested limit of {max_slots}")
    width = 260 + 6727*n
    row = int(ground(width), 2)
    for b in reversed(commands(program, values)):
        row, width = _load(1-b, row, width)
        row, width = _load(b, row, width)
    assert width == 260 + 7693*n
    left = ground(width + len(RING))[:len(RING)][::-1]
    return Row(format(row, f"0{width}b") + A7.words[state], -width, left)


def replay(initial, program, returns=0, check_left=0):
    """Advance one exact Rule 30 light cone for the sampled six-site packet."""
    ticks, site = sample(program, returns)
    lo = site - 5 - check_left
    bits = "".join(str(initial[i]) for i in range(site+ticks, lo-ticks-1, -1))
    x = int(bits, 2)
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    low = format(x & ((1 << (check_left+6)) - 1), f"0{check_left+6}b")[::-1]
    if low[:check_left] != ground(check_left):
        raise AssertionError("background did not return")
    return A7.words.index(low[-6:])


def conjunction():
    """The two-slot standalone AND proved in SevenFormula.and_gate."""
    return ((0, CODES[6]), (1, CODES[6]))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--replay", action="store_true", help="run the single-input physical cone")
    ap.add_argument("--pair", action="store_true", help="replay all four two-slot AND cases")
    args = ap.parse_args()
    f = ("and", ("not", 0), ("and", 1, 2))
    p = compile_formula(f)
    print("NOT x0 AND x1 AND x2")
    print(len(p), "active slots among", span(p), "total slots")
    print("first read at tick %d, site %d" % sample(p))
    for values in product((0, 1), repeat=3):
        print(values, "->", evaluate(p, values))
    if args.pair:
        p = conjunction()
        witnesses = []
        for a, b in product((0, 1), repeat=2):
            row = seed(p, [a, b])
            witnesses.append(row.data)
            states = [replay(row, p, k, check_left=1200) for k in range(3)]
            assert all(int(A7.words[s][5]) == (a & b) for s in states)
            print("inputs", a, b, "states", states, flush=True)
        for cells in zip(*witnesses):
            assert "".join(cells) in {"0000", "1111", "0011", "1100", "0101", "1010"}
    if args.replay:
        p = compile_formula(0)
        for bit in (0, 1):
            x = seed(p, [bit])
            for k in range(4):
                t, j = sample(p, k)
                state = replay(x, p, k, check_left=1200)
                print("x0", bit, "tick", t, "site", j, "value", A7.words[state][5])


if __name__ == "__main__":
    main()
