"""One common switch setting, two different records, two requested answers.

Each row uses unprocessed, alternating literals. The two-record search is
offline. A deployed row runs only Rule 30 and a single site supplies its bit.
"""

from itertools import product

from research.general.grid_product import grid_product as gp
from research.general.grid_wire import grid_wire as g


def width(k):
    if k < 0:
        raise ValueError("the schedule starts at zero")
    return 2 ** (2 * k + 3) - 6


def mix(x, y, terminal):
    if len(x) != len(y) or terminal not in (0, 1):
        raise ValueError("give one switch per data bit and one terminal bit")
    return "0" + "".join(a + b for a, b in zip(x, y)) + str(terminal)


def sample(data, x, y, terminal):
    tape = mix(x, y, terminal)
    t = gp.base(0) + len(tape)
    return next(g.run(g.packet(0, data, tape), t, 1, 1)).advance(t)[1]


def program(k, data, x, z, a, b):
    """Search switch assignments, using the final bit to set the polarity."""
    if len(x) != width(k) or len(z) != len(x) or x == z or {a, b} - {0, 1}:
        raise ValueError("use two distinct words of the scheduled length and two binary answers")
    first = next(i for i in range(len(x)) if x[i] != z[i])
    for settings in product("01", repeat=len(x) - first):
        y = "0" * first + "".join(settings)
        u = sample(data, x, y, 0)
        if (u ^ sample(data, z, y, 0)) == (a ^ b):
            return y, u ^ a
    raise AssertionError("the parity test guarantees a solution")


def decisions(data="110"):
    """At tick 30, pack every ten-bit word against 1,024 switch settings."""
    switches = list(range(2, 19, 2)) + [22]
    digits = list(range(1, 20, 2))
    row, mask = gp.lanes(0, data, switches + digits, 30, -2, 4)
    bits = gp.sensitive(row, mask).to_bytes(1024 * 128, "little")
    return [int.from_bytes(bits[i:i + 128], "little") for i in range(0, len(bits), 128)]


def main():
    data = "110"
    x, z = "00", "11"
    for a, b in product(range(2), repeat=2):
        y, u = program(0, data, x, z, a, b)
        values = sample(data, x, y, u), sample(data, z, y, u)
        print(f"{x}, {z} with switches {y} and terminal {u} give {values} at tick 15")
    print(f"{len(set(decisions(data)))} distinct decision tables at tick 30")


if __name__ == "__main__":
    main()
