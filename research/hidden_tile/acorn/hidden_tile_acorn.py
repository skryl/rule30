"""A stationary coincidence receiver with one regenerated bit, sampled every 22 ticks."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


CLOCK = 0x27FFEE
SECOND = 0x100000
STRIDE = 22
INSERT = 2072
PERIOD = 13123
MARK = "0111"
ENTRIES = frozenset((
    12, 14, 30, 46, 60, 78, 108, 110, 126, 142, 174, 188, 204, 222, 238, 254,
    270, 302, 316, 334, 382, 396, 398, 414, 430, 462, 478, 494, 524, 526, 542, 558,
    572, 590, 620, 622, 638, 654, 686, 700, 716, 734, 750, 766, 780, 782, 798, 814,
    828, 846, 878, 894, 910, 926, 942, 956, 974, 990, 1006, 1022,
))


def exterior():
    """Columns from site -1 to the west. The recurring part is read outwards."""
    a, b = CLOCK, SECOND
    sequence = []
    for _ in range(INSERT + PERIOD):
        sequence.append((a, b))
        turn = (a >> 1) | ((a & 1) << (STRIDE - 1))
        a, b = turn ^ (a | b), a
    assert (a, b) == sequence[INSERT]
    row = "".join(str(a & 1) for a, _ in sequence)
    return row[:INSERT][::-1], row[INSERT:]


PATCH, LEFT = exterior()


def install(z):
    """Put the low bit at site zero. A finite input word is followed by zeros."""
    if z < 0 or z % 1024 not in ENTRIES:
        raise ValueError("the ten lowest cells must be in the entrance set")
    return Row(PATCH + f"{z:b}"[::-1], -INSERT, LEFT)


def two(u, v):
    return 0x2B283A60458E ^ (u << 14) ^ (v << 24)


def gate(e, d):
    return 0x100C | (e << 1) | (d << 11)


def replay(z, count, backend="auto"):
    x = install(z)
    name, rows = sample(x, [(i, -1, 5) for i in range(STRIDE * count + 1)], backend)
    reg = "".join(s[2] for s in rows[::STRIDE])
    data = "".join(s[4] for s in rows[20::STRIDE])
    hits = [t for t, s in enumerate(rows) if s.startswith(MARK)]
    for n, d in enumerate(data):
        if int(reg[n + 1]) != (1 - int(reg[n]) | int(d)):
            raise AssertionError(("register", n))
    if hits != [STRIDE * n + 20 for n in range(count) if reg[n] == data[n] == "0"]:
        raise AssertionError("wrong detector timing")
    return name, reg, data, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", choices=("00", "01", "10", "11"))
    parser.add_argument("--rounds", type=int, default=32)
    args = parser.parse_args()
    print(*replay(two(*map(int, args.pair)), args.rounds))
