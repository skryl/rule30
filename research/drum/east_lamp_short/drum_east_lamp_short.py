"""Joint 11-slot compiler for all four-state binary-input transition tables."""
from functools import lru_cache

from research.drum.east_lamp_transducer import drum_east_lamp_transducer as machine
from research.drum.east_lamp_transducer.drum_east_lamp_transducer import ALPHABET, apply


@lru_cache(maxsize=1)
def shortest():
    """For each map pair, minimize literal uses in exactly ten quiet slots."""
    moves = [[apply(g, m) for m in range(256)] for g in range(16)]
    paths = {0xe4e4: (0, 0)}
    for i in range(10):
        layer = {}
        for op, (lo, hi) in ALPHABET.items():
            left, right = moves[lo], moves[hi]
            mask = op << (5*i)
            for state, (used, word) in paths.items():
                cost = used + (lo != hi)
                if cost > 3:
                    continue
                target = left[state & 255] | (right[state >> 8] << 8)
                if target not in layer or cost < layer[target][0]:
                    layer[target] = cost, word | mask
        paths = layer
    if len(paths) != 65536:
        raise AssertionError("missing map pairs")
    return tuple(paths[i][1] for i in range(65536))


@lru_cache(maxsize=256)
def before_marker(mapping):
    """Gate 6 has order three. Its inverse is two applications of gate 6."""
    return apply(6, apply(6, mapping))


def word(low, high):
    if any(not isinstance(m, int) or m not in range(256) for m in (low, high)):
        raise ValueError("expected two four-state maps")
    return shortest()[before_marker(low) | (before_marker(high) << 8)]


def program(low, high):
    packed = word(low, high)
    return tuple((packed >> (5*i)) & 31 for i in range(10))+(6,)


def lane(low, high):
    """Two ternary truth tables, one per output coordinate."""
    return sum(((m >> (2*i+b)) & 1) << (2*i+d+8*(1-b))
               for d, m in enumerate((low, high)) for b in range(2) for i in range(4))


def verify():
    """Check every opcode, target map, marker, packed lane and input count."""
    moves = [[apply(g, m) for m in range(256)] for g in range(16)]
    counts = [0]*4
    seen = set()
    for low in range(256):
        for high in range(256):
            key = lane(low, high)
            if key not in range(65536) or key in seen:
                raise AssertionError(("lane", low, high, key))
            seen.add(key)
            code = program(low, high)
            copies = sum(op >= 16 for op in code)
            if copies > 3 or code[-1] != 6 or 6 in code[:-1]:
                raise AssertionError(("program", low, high, code))
            x, y = 0xe4, 0xe4
            for op in code[:-1]:
                left, right = ALPHABET[op]
                x, y = moves[left][x], moves[right][y]
            if moves[6][x] != low or moves[6][y] != high:
                raise AssertionError(("target", low, high, code))
            counts[copies] += 1
    return tuple(counts)


def install(data, maps, a=0, b=0, backend="auto", right="0"):
    return machine.install(data, maps, a, b, backend, right, compiler=program, slots=11)


def replay(data, maps, a=0, b=0, backend="auto", right="0"):
    return machine.replay(data, maps, a, b, backend, right, compiler=program, slots=11)


def diagnostic(data, maps, j, a=0, b=0, backend="auto", right="0"):
    return machine.diagnostic(data, maps, j, a, b, backend, right, compiler=program, slots=11)


if __name__ == "__main__":
    machine.main(replay, 11, __doc__)
