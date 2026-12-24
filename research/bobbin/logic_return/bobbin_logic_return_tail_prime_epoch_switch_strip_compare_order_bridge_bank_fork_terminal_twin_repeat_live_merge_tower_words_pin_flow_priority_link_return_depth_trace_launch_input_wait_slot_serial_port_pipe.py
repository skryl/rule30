"""Four-cell packets on an ordinary two-tick Rule 30 sweep."""

from itertools import product
from random import Random

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PACKETS = tuple(product((0, 1), repeat=4))


def mask(a, b, c, d):
    return (a | b) & (c == d)


def write(register, packet):
    raw = register+packet
    return tuple(raw[i+4] ^ mask(*raw[i:i+4]) for i in range(4))


def recover(register, written):
    bits = list(register)
    for value in written:
        bits.append(value ^ mask(*bits[-4:]))
    return tuple(bits[4:])


def codes(program):
    """One physical code for each unread suffix. No input carry is used."""
    stages = [()]*(len(program)+1)
    for j in reversed(range(len(program))):
        cell = list(program[j])
        if len(cell) != 4 or set(cell)-{0, 1}:
            raise ValueError("a packet contains four bits")
        for digit in stages[j+1]:
            cell.append(digit ^ mask(*cell[-4:]))
        stages[j] = tuple(cell)
    return stages


def board(enable, program):
    if enable not in (0, 1):
        raise ValueError("a binary enable is required")
    raw = (0, 0, 0, enable)+codes(program)[0]
    return Row("".join(map(str, raw[::-1])), -26-len(raw)+1)


def replay(enable, program, sweeps=3, backend="auto"):
    if sweeps < 1 or not program:
        raise ValueError("nonempty program and positive sweep count required")
    row = board(enable, program)
    size = len(program)
    desired = []
    snapshots = []
    for s in range(sweeps):
        stages = codes(program)
        snapshots.append(program)
        register = (0, 0, 0, enable)
        following = []
        for j, code in enumerate(stages):
            t = 2*(s+j)
            expected = register+code
            desired.append(((t, row.start+t, len(expected)), expected, s, j))
            if j != size:
                revised = write(register, program[j])
                if recover(register, revised) != program[j]:
                    raise AssertionError("noninvertible sweep")
                register = revised
                following.append(register)
        program = tuple(following)
    desired.sort()
    name, words = sample(row, [q for q, *_ in desired], backend)
    for (_, expected, s, j), physical in zip(desired, words):
        if tuple(map(int, physical[::-1])) != expected:
            raise AssertionError(("control or unread data", s, j, physical, expected))
    return name, snapshots


def counter(enable, rest, sweeps=16, backend="auto"):
    name, snapshots = replay(enable, ((0, 0, 1, 0),)+tuple(rest), sweeps, backend)
    values = []
    for t, program in enumerate(snapshots):
        u, x, y, z = program[0]
        values.append(1-y+2*z)
        if u or x or values[-1] != t*enable % 4:
            raise AssertionError(program[0])
    return name, values


if __name__ == "__main__":
    random = Random(3016)
    for e in (0, 1):
        extra = tuple(random.choice(PACKETS) for _ in range(63))
        print("64 packets, 32 sweeps", e, counter(e, extra, 32))
