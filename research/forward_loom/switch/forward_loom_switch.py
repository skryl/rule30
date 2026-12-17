"""Run arbitrary three-state transformations on one ordinary Rule 30 row."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary


OPS = {"s": (1, 0, 2), "c": (1, 2, 0), "m": (1, 2, 2)}
KEY = {"s": "", "c": bits(117, 7), "m": "00"}
PROFILE = ((49, 817), (609,), (429,))
LEFT = "".join(bit(123-i) for i in range(143))
PERIOD = LEFT[::-1]


def evaluate(ops, state):
    for op in ops:
        state = OPS[op][state]
    return state


BLOCK = {}
for _seq in product(OPS, repeat=4):
    BLOCK.setdefault(tuple(evaluate(_seq, b) for b in range(3)), "".join(_seq))


def build(commands):
    return "".join(BLOCK[tuple(cmd)] for cmd in commands)


def plate(phase, n):
    """Increasing sites starting at phase, on the unperturbed plate."""
    k = (phase+19) % 143
    return (PERIOD * ((n+k+142)//143))[k:k+n]


@lru_cache(maxsize=12)
def boundary(ticks):
    return tuple(sum(int(bit(p-40*k)) << k for k in range(1, ticks+1))
                 for p in (124, 125))


def invert(target, ticks):
    """Each integer is a column along a unit-speed ray, in reverse time.

    With two adjacent columns available, a prefix XOR gives the next
    column. The original target supplies only its bit zero.
    """
    a, b = boundary(ticks)
    mask = (2 << ticks)-2
    steps = tuple(1 << j for j in range(ticks.bit_length()))
    out = []
    for c in reversed(target):
        x = ((a | b) & mask) | int(c)
        for step in steps:
            x ^= x << step
        out.append(str(x >> ticks & 1))
        a, b = x, a
    return "".join(reversed(out))


@lru_cache(maxsize=8)
def west(ticks, width):
    raw = plate(124-width, width)[:-2]+"00"
    return invert(raw, ticks)


@lru_cache(maxsize=12)
def controller(ops):
    """Initial cells 8-D through the cell immediately before the register."""
    raw = plate(124-8034*len(ops), 8034*len(ops))
    for op in reversed(ops):
        letter = KEY[op]
        raw = invert(raw, 78) + plate(124-117, 117-len(letter)) + letter
    return raw


def encode(ops, state, suffix="", *, through=None):
    """The full Lean encoding, optionally clipped outside a finite cone.

    For sampling through D+k the leftmost consulted site is -2-D-k.
    """
    if state not in range(3) or set(ops)-set(OPS):
        raise ValueError("use s, c, m and state 0, 1 or 2")
    d = 5434*len(ops)
    width = 143*(d//4+1)-d
    if through is not None:
        if through < d:
            raise ValueError("the sample horizon must include the command")
        width = min(width, 10+through-d)
    start = 8-d-width
    data = west(d, width)+controller(ops)+bits(PROFILE[state][0], 10)+binary(suffix)
    return Row(data, start, plate(116+start-143, 143)[::-1])


def replay(ops, state, suffix="", backend="auto"):
    d = 5434*len(ops)
    horizon = d+120
    row = encode(ops, state, suffix, through=horizon)
    alarms = [(t, -2, 4) for t in range(horizon+1)]
    tags = [(78*k, 8+13*(209*len(ops)-3*k)+2, 3) for k in range(len(ops)+1)]
    windows = sorted(alarms+tags+[(d, 4, 12)])
    mode, cells = sample(row, windows, backend)
    v = dict(zip(windows, cells, strict=True))
    for i, key in enumerate(tags):
        if v[key][::2] != ("01", "00", "10")[state]:
            raise AssertionError(("register", key, state, v[key]))
        if i < len(ops):
            state = OPS[ops[i]][state]
    if v[d, 4, 12] != bits((0x312, 0x612, 0xad2)[state], 12):
        raise AssertionError(("arrival", state, v[d, 4, 12]))
    first = next((t for t, j, w in alarms if v[t, j, w] == "0011"), None)
    expected = d+16 if state == 0 else None
    if first != expected:
        raise AssertionError(("alarm", first, expected))
    return mode, state, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="?", default="cm")
    parser.add_argument("--suffix", default="")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for b in range(3):
        print(args.ops, b, replay(args.ops, b, args.suffix, args.backend))
