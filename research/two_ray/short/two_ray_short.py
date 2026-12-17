"""A short, orbit-separating input for stored two-counter programs.

The observer reconstructs the table and counters from the evolving row.
The phase used to form the initial record is never an observer input.
The Python backend uses exponential space. Keep replay examples small.
"""
import argparse

from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State, lanes, send
from research.two_ray.overview.two_ray_columns import Orbit, marker
from research.two_ray.overview.two_ray_stored import decode, encode


def install(record, prefix="10"):
    """Keep the rightmost sites up to and including the last record ray."""
    t = marker.phase(record)
    d = marker.distance(len(record)-1)
    suffix = "".join(str(marker.bit(t, j)) for j in range(d, -1, -1))
    data = prefix+suffix
    return Row(data, 15-len(data))


def read(orbit, t):
    """Read just through the last unary terminator. No counter supplied."""
    width = orbit.width+2*t
    m = 0
    while not orbit.digit(t, 7+m):
        if m >= width:
            raise ValueError("missing size field")
        m += 1
    n = (m+1)*(4+2*m)
    rom = tuple(orbit.digit(t, 7+i) for i in range(n))
    table = decode(rom)
    pointer = tuple(orbit.digit(t, 7+n+i) for i in range(m+1))
    head = orbit.word(t, 7)
    bits = list(head+pointer)
    i = 7+n+m+1
    active = [head[1], head[4]]
    while any(active):
        for side in (0, 1):
            v = orbit.digit(t, i)
            bits.append(v)
            active[side] &= v
            i += 1
    x, y = lanes(bits, len(table))
    state = State(pointer.index(1), len(x)-1, len(y)-1)
    return table, state, rom, tuple(bits)


def observe(orbit):
    """Start at the current row and seek the first match after each decision."""
    t = 0
    while True:
        table, state, rom, bits = read(orbit, t)
        if bits[6]:
            yield t, table, state, None
            return
        zero = orbit.bit(t+14, 9)
        yield t, table, state, zero
        desired = send(table, bits, zero)
        t = orbit.phase(desired[:7]+rom+desired[7:], t+15)


def replay(table, state, steps, prefix="10"):
    """Cross-check the complete physical record at every observed date."""
    if steps < 0:
        raise ValueError("negative step count")
    row = install(encode(table, state), prefix)
    orbit = Orbit(int(row.data, 2))
    for i, (t, actual, live, zero) in enumerate(observe(orbit)):
        expected = encode(table, state)
        if live != state or actual != tuple(table) or orbit.word(t, len(expected)) != expected:
            raise AssertionError(("record", i, t, live, state))
        branch = int(not (expected[1] if expected[3] else expected[4]))
        if zero != (None if expected[6] else branch):
            raise AssertionError(("branch", i, zero))
        yield t, live, zero
        if i == steps or zero is None:
            return
        state = state.step(table)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axis", choices=("X", "Y"), default="X")
    parser.add_argument("--prefix", default="10")
    args = parser.parse_args()
    drain = (("dec"+args.axis, 0, 1), ("halt",))
    initial = State(0, 1, 1)
    print(install(encode(drain, initial), args.prefix))
    for time, s, result in replay(drain, initial, 3, args.prefix):
        print(time, s, result)
