"""Three independent bits with a conditional write on ordinary Rule 30."""

from argparse import ArgumentParser
from functools import lru_cache

from research.drum.east_lamp.drum_east_lamp import INITIAL, TURN, stock
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


def seed(a, b, c):
    if any(bit not in (0, 1) for bit in (a, b, c)):
        raise ValueError("expected three input bits")
    return INITIAL ^ ((1-a) << 13) ^ (b << 68) ^ (c << 90)


@lru_cache(maxsize=8)
def word(a, b, c):
    """Predict the register prefix at the first slot boundary."""
    z = seed(a, b, c)
    for _ in range(225):
        z = _evolve((z << 19) | TURN, 13)
    return z % (1 << 660)


@lru_cache(maxsize=1)
def taps():
    """For gate g, return (tick, site) relative to an unedited slot.

    The truth table index is a+2*b+4*c. A cell at index k of the
    shrinking prefix after t steps has physical offset k+t.
    """
    words = [word(i & 1, (i >> 1) & 1, i >> 2) for i in range(8)]
    points = {}
    for t in range(12):
        for k in range(660-2*t):
            g = sum(((z >> k) & 1) << i for i, z in enumerate(words))
            points.setdefault(g, (t, k+t))
        words = [_evolve(z, 1) for z in words]
    return tuple(points[g] for g in range(256))


def install(a, b, c, slots, backend="auto", right="0"):
    if slots < 1:
        raise ValueError("expected a positive number of slots")
    z = seed(a, b, c)
    west = stock((TURN,)*(225+90*slots), backend)
    return Row(west+f"{z:0710b}"[::-1], -len(west)-12, "0", right)


def replay(a, b, c, slots=3, backend="auto", right="0", *, writes=()):
    """Only the optional diagnostic write pairs (B,C) change the orbit."""
    if len(writes) > slots or any(len(binary(w)) != 2 for w in writes):
        raise ValueError("expected at most one pair of bits per slot")
    row = install(a, b, c, slots, backend, right)
    commands = [(13*k, -31-6*k, 19) for k in range(225+90*slots)]
    states = [(2925+1170*j, -1362-540*j, 660) for j in range(slots+1)]
    early = [(t+1, x+516, 1) for t, x, _ in states[:-1]]
    lamps = [(t+47, x-7, 1) for t, x, _ in states[:-1]]
    late = [(t+52, x+493, 1) for t, x, _ in states[:-1]]
    # After a diagnostic edit only the next complete boundary restores
    # every cone, so check all the taps of each unedited slot.
    gates = [[(t+dt, x+dx, 1) for dt, dx in taps()]
             for t, x, _ in states[len(writes):-1]]
    windows = sorted(commands + states + early + lamps + late +
                     [p for group in gates for p in group])
    expected = [(a, b, c)]
    flips = []
    for j in range(slots):
        if j < len(writes):
            v, w = map(int, writes[j])
            # The first cell is a different function on the inactive branch.
            if w != (b or c if a else 1-c):
                flips.append(early[j][:2])
            if v != int(not (a and b)):
                flips.append(late[j][:2])
        else:
            v, w = 1-b, 1-c
        b, c = (v, c) if a else (b, w)
        expected.append((a, b, c))
    name, result = sample(row, windows, backend, flips=flips)
    raw = {p: int(s[::-1], 2) for p, s in zip(windows, result)}
    if any(raw[p] != TURN for p in commands):
        raise AssertionError("western command mismatch")
    for j, (a, b, c) in enumerate(expected):
        z = raw[states[j]]
        if (z != word(a, b, c) or
                tuple((z >> k) & 1 for k in (17, 655, 521)) != (a, b, c)):
            raise AssertionError(("register", j, a, b, c))
        if len(writes) <= j < slots:
            for g, p in enumerate(gates[j-len(writes)]):
                if raw[p] != ((g >> (a+2*b+4*c)) & 1):
                    raise AssertionError(("gate", g, j, a, b, c))
        if j < slots:
            if raw[lamps[j]] != a or raw[late[j]] != (not (a and b)):
                raise AssertionError(("lamp or late port", j, a, b, c))
            if raw[early[j]] != (b or c if a else 1-c):
                raise AssertionError(("early port", j, a, b, c))
    return name, tuple(expected), tuple((raw[v], raw[w]) for v, w in zip(late, early))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", type=binary, help="three bits, selector first")
    parser.add_argument("--slots", type=int, default=3)
    parser.add_argument("--writes", nargs="+", default=(), help="optional port overrides B,C")
    args = parser.parse_args()
    if len(args.data) != 3:
        parser.error("need three bits")
    print(replay(*map(int, args.data), args.slots, writes=args.writes))
