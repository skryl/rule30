"""A pair of fixed literal sites for any four-state transition on one input."""

from functools import lru_cache

from research.drum.east_lamp_transducer import drum_east_lamp_transducer as machine
from research.drum.east_lamp_short.drum_east_lamp_short import before_marker

# The two suffixes of each route are for its direct and complementary pins.
# Gates are specified as truth tables in order 00,01,10,11 with low bit first.
EXTRA = (
    ((6, 9), (346118, 432257, 326407, 190478, 396266),
     (175899, 209856, 457686, 320957, 383664)),
    ((12, 5), (84012, 84116, 355938, 445440, 438117),
     (309828, 365587, 172512, 445238, 328591)),
    ((12, 1), (426921, 324952, 161899, 6805, 170522),
     (179836, 43114, 321311, 87541, 424024)),
    ((1, 7), (171877, 174508, 98069, 490422, 230714),
     (383353, 359459, 81008, 379115, 279022)),
)

# In a conditional nibble, the low bit selects the polarity.
PAIRS = ((12, 6), (12, 8)) + tuple(entry[0] for entry in EXTRA)
CHOICES = tuple(p[::sign] for p in PAIRS for sign in (1, -1))


@lru_cache(maxsize=1)
def joint():
    """Reach every target pair with inputs always at slots two and five."""
    move = [[machine.apply(g, i) for i in range(256)] for g in range(16)]
    common = tuple((g, g) for g in range(16))
    states = {0xe4e4: 0}
    for i in range(8):
        next_states = {}
        for nibble, (low, high) in enumerate(CHOICES if i in (2, 5) else common):
            u, v = move[low], move[high]
            mask = nibble << (4*i)
            for state, prefix in states.items():
                output = u[state & 255] | v[state >> 8] << 8
                next_states.setdefault(output, prefix | mask)
        states = next_states
    if len(states) != 65536:
        raise AssertionError("incomplete family of transitions")
    return tuple(states[i] for i in range(65536))


def word(low, high):
    if any(not isinstance(m, int) or m not in range(256) for m in (low, high)):
        raise ValueError("expected two four-state maps")
    return joint()[before_marker(low) | (before_marker(high) << 8)]


def program(low, high):
    packed = word(low, high)
    code = []
    for i in range(8):
        n = packed >> (4*i) & 15
        if i in (2, 5):
            code.append(16+n if n < 4 else 28+n)
        else:
            # Constant one on the front pin implements a quiet XOR.
            code.append((16, 1) if n == 6 else n)
    return tuple(code)+(6,)


def verify():
    """Check all pair maps, both fixed literal positions and the unique marker."""
    moves = [[machine.apply(g, i) for i in range(256)] for g in range(16)]
    gates = dict(machine.ALPHABET)
    for i, pair in enumerate(CHOICES[4:]):
        gates[32+i] = pair
    for low in range(256):
        for high in range(256):
            x, y = 0xe4, 0xe4
            code = program(low, high)
            pins = []
            for i, k in enumerate(code[:-1]):
                if isinstance(k, tuple):
                    u = v = gates[k[0]][k[1]]
                else:
                    if k >= 16:
                        pins.append(i)
                    u, v = gates[k]
                x, y = moves[u][x], moves[v][y]
            if pins != [2, 5] or code[-1] != 6 or moves[6][x] != low or moves[6][y] != high:
                raise AssertionError(("mapping", low, high, code))
    return len(joint())


def install(data, maps, a=0, b=0, backend="auto", right="0"):
    return machine.install(data, maps, a, b, backend, right, compiler=program, slots=9, extra=EXTRA)


def replay(data, maps, a=0, b=0, backend="auto", right="0"):
    return machine.replay(data, maps, a, b, backend, right, compiler=program, slots=9, extra=EXTRA)


def diagnostic(data, maps, j, a=0, b=0, backend="auto", right="0"):
    return machine.diagnostic(data, maps, j, a, b, backend, right, compiler=program, slots=9,
                              extra=EXTRA)


if __name__ == "__main__":
    machine.main(replay, 9, __doc__)
