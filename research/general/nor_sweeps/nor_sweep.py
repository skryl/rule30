"""NOR gates and recurrent command reads on the Rule 30 one-site orbit.

Use Python's packed integers in the left-moving frame. In this frame
a fixed right-moving address j is at bit j+2*t of row t. Clipping high
bits does not affect any retained cell.
"""

from argparse import ArgumentParser


def rows(ticks, width):
    """Return the low width bits of rows 0 through ticks inclusive."""
    if ticks < 0 or width < 1:
        raise ValueError("nonnegative ticks and positive width required")
    mask = (1 << width) - 1
    data = [1]
    for _ in range(ticks):
        row = data[-1]
        data.append(((row << 2) ^ ((row << 1) | row)) & mask)
    return data


def read(data, t, j):
    """Return the bit at physical site j+t."""
    k = j + 2 * t
    return 0 if k < 0 else (data[t] >> k) & 1


def taps(data, n, width):
    """Clock.seek for n small taps, with an explicit search cap."""
    found = []
    for i in range(n):
        p = 1 << i
        for k in range(1, width):
            if (k + 1) * p >= len(data):
                break
            if (data[k * p] ^ data[(k + 1) * p]) >> k & 1:
                found.append(k)
                break
        else:
            raise ValueError("tap search reached the width limit")
        if len(found) <= i:
            raise ValueError("tap search reached the time limit")
    return found


def gate(data, t, j):
    """Check a literal marker, both NOR inputs and its computed output."""
    if not read(data, t, j - 1):
        raise ValueError("missing high NOR marker")
    c, a = read(data, t, j), read(data, t, j + 1)
    y = read(data, t + 1, j - 1)
    if y != int(not (c or a)):
        raise AssertionError("failed NOR transition")
    return c, a, y


def histories(data, s, offsets):
    """Read a command history at one address, for same-parity tap positions."""
    p = offsets[0] % 2
    if any(k % 2 != p for k in offsets):
        raise ValueError("tap parities do not agree")
    j = p - 2 * s
    return tuple(gate(data, s + k // 2 + 1, j)[0] for k in offsets)


def block(data, t, low, width):
    return sum(read(data, t, low + r) << r for r in range(width))


def evolve(data, start, stop, low, width, word):
    """Evolve any edited block, supplying the two actual right neighbors."""
    mask = (1 << width) - 1
    for t in range(start, stop):
        x = word | (block(data, t, low + width, 2) << width)
        word = (x ^ ((x >> 1) | (x >> 2))) & mask
    return word


def returns(data, t, u, low, width):
    return all(evolve(data, t, u, low, width, w) == w for w in range(1 << width))


def witness(data, s=4004):
    """A short writer and two effective reads with a full three-cell return."""
    j, t, u, v = -2 * s, s + 1, s + 5, s + 33
    if gate(data, t - 1, j + 1) != (1, 0, 0):
        raise ValueError("missing NOR writer")
    if not returns(data, u, v, j - 1, 3):
        raise ValueError("three-cell return failed")
    changed = block(data, t, j - 1, 3) ^ 2
    for r in (u, v):
        if gate(data, r, j) != (0, 0, 1):
            raise ValueError("missing effective NOR reader")
        if evolve(data, t, r, j - 1, 3, changed) != 3:
            raise AssertionError("changed command did not reach reader")
        if evolve(data, t, r + 1, j - 1, 3, changed) & 1:
            raise AssertionError("changed result did not affect answer")
    late = next(r for r in range(u + 1, v)
                if block(data, r, j - 1, 3) == 3)
    return j, t, u, late, v


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--history", choices=("00", "01", "10", "11"), default="01")
    args = parser.parse_args()
    data = rows(4300, 512)
    positions = taps(data, 4, 512)
    print("First four tap positions", positions)
    for pair in (positions[::2], positions[1::2]):
        s = next(r for r in range(4000, 4016)
                 if histories(data, r, pair) == tuple(map(int, args.history)))
        print(f"Taps {pair} read {args.history} at address {pair[0] % 2 - 2*s}")
    j, t, u, late, v = witness(data)
    print(f"NOR writes 0 at address {j}, tick {t}")
    for r in (u, late, v):
        c, a, y = gate(data, r, j)
        print(f"Tick {r} reads {c}, NOR({c},{a}) = {y}")
    print(f"All 8 local states return from tick {u} to tick {v}.")
    print(f"Changing just the writer result flips both answers at {u+1} and {v+1}.")


if __name__ == "__main__":
    main()
