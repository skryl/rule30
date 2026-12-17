"""Compile a pair of input-selected four-state transitions into Lamp slots."""
from argparse import ArgumentParser
from functools import lru_cache

from research.drum.east_lamp.drum_east_lamp import (CONTROL, CONTROL_FLIP, ENTRY, GATES, PRIME, SCRIPT,
                            initial_pair, stock)
from research.drum.east_lamp_logic.drum_east_lamp_logic import pair_programs
from research.drum.east_lamp_reader.drum_east_lamp_reader import path
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

# For input d, preserve the pending bit B, and write A if d=0 or A AND B if d=1.
# The second route accepts the complementary physical pin.
RESTRICT = (331801, 213959, 281795, 58751, 212681)
RESTRICT_FLIP = (354788, 445437, 116556, 377205, 434715)

# Encodings 0..15 for binary gates (6 reserved for the visible boundary),
# 16/17 for direct/complemented front, 18/19 for direct/complemented restriction.
ALPHABET = {i: (i, i) for i in range(16) if i != 6}
ALPHABET.update({16: (12, 6), 17: (6, 12), 18: (12, 8), 19: (8, 12)})


def step(gate, q):
    return 2*(q & 1) + ((gate >> q) & 1)


def apply(gate, mapping):
    """Pack the four output states in little-endian two-bit fields."""
    return sum(step(gate, (mapping >> (2*i)) & 3) << (2*i) for i in range(4))


@lru_cache(maxsize=1)
def recipes():
    """Synthesize all conditional shifts, minimizing copies among seven-slot codes."""
    identity = 0xe4
    moves = [[apply(g, m) for m in range(256)] for g in range(16)]
    paths = {(identity, identity): (0, ())}
    for _ in range(7):
        layer = {}
        for key, (lo, hi) in ALPHABET.items():
            left, right = moves[lo], moves[hi]
            for (x, y), (used, path) in paths.items():
                state = left[x], right[y]
                cost = used + (lo != hi)
                if state not in layer or cost < layer[state][0]:
                    layer[state] = cost, path+(key,)
        paths = layer
    return tuple(paths[moves[i][identity], moves[j][identity]][1]
                 for i in range(16) for j in range(16))


@lru_cache(maxsize=256)
def stage(mapping):
    """Three gates whose result becomes mapping after a final XOR shift."""
    if not isinstance(mapping, int) or mapping not in range(256):
        raise ValueError("expected a four-state map packed into eight bits")
    first = sum((mapping >> (2*i+1) & 1) << i for i in range(4))
    second = sum((mapping >> (2*i) & 1) << i for i in range(4))
    return pair_programs()[first ^ second, first]


def program(low, high):
    """Opcodes depend only on the two transition maps, independent of the input."""
    return sum((recipes()[16*x+y] for x, y in zip(stage(low), stage(high))), ())+(6,)


def verify():
    """Check each conditional shift, then all 65,536 pairs of transition maps."""
    identity = 0xe4
    shifts = []
    for index, word in enumerate(recipes()):
        if len(word) != 7 or sum(k >= 16 for k in word) > 2 or 6 in word:
            raise AssertionError(("invalid recipe", index, word))
        pair = []
        for d, g in enumerate(divmod(index, 16)):
            mapping = identity
            for letter in word:
                mapping = apply(ALPHABET[letter][d], mapping)
            if mapping != apply(g, identity):
                raise AssertionError(("shift", word, g, d))
            pair.append(mapping)
        shifts.append(pair)
    for low in range(256):
        for high in range(256):
            for d, target in enumerate((low, high)):
                state = list(range(4))
                for x, y in zip(stage(low), stage(high)):
                    table = shifts[16*x+y][d]
                    state = [table >> (2*q) & 3 for q in state]
                result = sum(step(6, q) << (2*i) for i, q in enumerate(state))
                if result != target:
                    raise AssertionError(("composition", low, high, d, result))
    return len(shifts), 256**2


def install(data, maps, a=0, b=0, backend="auto", right="0", *, compiler=program, slots=22,
            extra=(), display=False):
    """Build the exact finite western cone including one final quiet slot."""
    if a not in (0, 1) or b not in (0, 1) or not binary(data) or len(data) != len(maps):
        raise ValueError("expected two bits and one map pair per input")
    seq = PRIME
    literals = {}
    for j, (bit, pair) in enumerate(zip(data, maps)):
        code = compiler(*pair)
        if len(code) != slots:
            raise ValueError("instruction count differs from schedule")
        for i, instruction in enumerate(code):
            # A pair denotes a fixed control value, independent of the fresh input.
            fixed = isinstance(instruction, tuple)
            letter, d = instruction if fixed else (instruction, int(bit))
            seq += SCRIPT[:329]
            if letter < 16:
                seq += GATES[letter]
            else:
                if display and letter < 18:
                    # Only the first front in a group emits the positive display mark.
                    polarity = int(i != 0) ^ (letter & 1)
                    fixed = True
                else:
                    polarity = int(stock(seq+ENTRY["L"][:1], backend)[11])
                physical_pin = d ^ polarity
                if letter < 18:
                    routes = CONTROL, CONTROL_FLIP
                elif letter < 32:
                    routes = RESTRICT, RESTRICT_FLIP
                else:
                    routes = extra[(letter//2) % 4][1:]
                seq += ENTRY["LH"[physical_pin]][:1] + routes[polarity ^ (letter & 1)]
                if not fixed:
                    literals[-10546-12540*(slots*j+i)] = int(bit)
            seq += SCRIPT[335:]
    seq += SCRIPT[:329] + GATES[12] + SCRIPT[335:]
    west = stock(seq, backend)
    through = 7247+8580*slots*len(data)
    cut = path(through)-38-through
    row = Row(west[cut+12+len(west):] + initial_pair(a, b), cut, "0", right)
    if any(row[i] != v for i, v in literals.items()):
        raise AssertionError("incorrect input site")
    return row, through, literals


MARKER = f"{23943106602816:045b}"[::-1]


def read(window):
    """A fixed predicate on x-38 through x+81, independent of tick or program."""
    if len(window) != 120 or set(window) - set("01"):
        raise ValueError("expected a 120-cell neighborhood")
    if not window.startswith(MARKER):
        return None
    return int(window[76+38]), int(window[81+38])


def replay(data, maps, a=0, b=0, backend="auto", right="0", *, compiler=program, slots=22, extra=()):
    row, through, literals = install(data, maps, a, b, backend, right, compiler=compiler,
                                     slots=slots, extra=extra)
    windows = [(t, path(t)-38, 120) for t in range(through+1)]
    name, samples = sample(row, windows, backend)
    actual = [(t, pair) for t, z in enumerate(samples) if (pair := read(z)) is not None]
    expected = []
    q = 2*a+b
    for j, (d, pair) in enumerate(zip(map(int, data), maps)):
        q = (pair[d] >> (2*q)) & 3
        expected.append((7247+8580*(slots*(j+1)-1), divmod(q, 2)))
    if actual != expected:
        raise AssertionError(("all-tick readout", actual, expected))
    return name, through, len(literals), tuple(actual)


def diagnostic(data, maps, j, a=0, b=0, backend="auto", right="0", *, compiler=program, slots=22, extra=()):
    """Compare all state dates after a single generated port flip."""
    if j < 0 or j+1 >= len(data):
        raise ValueError("expected a group with at least one successor")
    row, _, _ = install(data, maps, a, b, backend, right, compiler=compiler, slots=slots,
                        extra=extra)
    dates = [7247+8580*(slots*(i+1)-1) for i in range(len(data))]
    windows = [(t, path(t)-38, 120) for t in dates]
    time = 10452+8580*(slots*(j+1)-1)
    change = time, path(time)+517
    results = []
    for edit in (False, True):
        _, samples = sample(row, windows, backend, flip=change if edit else None)
        pairs = tuple(map(read, samples))
        q = 2*a+b
        for i, (bit, choices) in enumerate(zip(map(int, data), maps)):
            q = choices[bit] >> (2*q) & 3
            if pairs[i] != divmod(q, 2):
                raise AssertionError(("feedback", i, pairs[i], q))
            if edit and i == j:
                q ^= 1
        results.append(pairs)
    return change, *results


def main(run=replay, slots=22, description=__doc__):
    parser = ArgumentParser(description=description)
    parser.add_argument("data", help=f"binary inputs, one per {slots}-slot transition")
    parser.add_argument("--low", type=lambda x: int(x, 16), default=0, help="map for zero in hex")
    parser.add_argument("--high", type=lambda x: int(x, 16), default=0x1e, help="map for one in hex")
    parser.add_argument("--a", type=int, choices=(0, 1), default=0)
    parser.add_argument("--b", type=int, choices=(0, 1), default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    pairs = ((args.low, args.high),)*len(args.data)
    name, through, sites, found = run(args.data, pairs, args.a, args.b, args.backend)
    print(name, "through tick", through, "literal sites", sites)
    for t, q in found:
        print("tick", t, "path", path(t), "state", *q)


if __name__ == "__main__":
    main()
