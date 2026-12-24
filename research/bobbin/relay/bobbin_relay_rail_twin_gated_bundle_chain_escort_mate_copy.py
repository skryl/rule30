"""Compare actual Rule 30 patches around two translated stock pins.

These short rows exercise the copying mechanism. Neither of the finite
test rows is a full-size interpreter input.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_mate import (
    PIN, data, film, lit, plus, wall,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def corridor(d, argument, step, modulus, deadline):
    """Choose a whole-period displacement with the prescribed phases."""
    if min(d, modulus) <= 0 or min(argument, step, deadline) < 0:
        raise ValueError("invalid dimension, grid, argument or deadline")
    pitch = 42 * 64 * 50000 * d * (d + 1)
    period = pitch * d
    stock = pitch * (d + 1) * argument
    advance = period * modulus * (stock + deadline + 1 + step)
    return 370080 * advance, 543348 * advance


def rows(frame, debit, depth, radius):
    if min(frame, depth, radius) < 0:
        raise ValueError("negative length")
    point = plus(PIN, wall(frame, debit))
    t, x, _ = lit(point)
    if t < depth:
        raise ValueError("window extends into negative time")
    return [(t + h, x - radius, 2 * radius + 1) for h in range(-depth, depth+1)]


def replay(backend="auto", depth=64, radius=512):
    """Two distinct finite loads with identical stock repeating every two frames."""
    stripe = film(3, (0, 1)*4)
    a, b = Row(data(4), 408, stripe), Row(data(2), 408, stripe)
    first, second = rows(1, 0, depth, radius), rows(3, -28, depth, radius)
    name, one = sample(a, first, backend)
    other, two = sample(b, second, backend)
    if one != two or one[depth][radius] != "1":
        raise RuntimeError("translated physical windows failed to agree at the high pin")
    return name, other, (len(one), len(one[0])), first[depth], second[depth]


if __name__ == "__main__":
    print(replay())
