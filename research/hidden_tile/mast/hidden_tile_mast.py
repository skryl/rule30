"""Replay both Mast installations and compare their one-cell interventions.

No boundary values are supplied during a replay. The western margin is
longer than the whole observation horizon. The separate finite invariant
check uses both choices of the unrestricted cell beyond its window.
"""

from itertools import product


CLOCK = 0x377F
SIGNAL = 0x546C4
LOCKS = ((364, 3724, 700, 3920), (364, 3724, 448, 630))
FIXED = (
    (0xC6, 0x6A, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
     0xAB, 0xA8, 0xAD, 0xA4, 0xBE, 0x82),
    (0x2CC9DC7, 0x277E468, 0x3903EAD, 0xF842A4, 0x10CE6BF,
     0x1973A80, 0xF1CAC1, 0x31A7A62, 0x1AB8BB7, 0x2A8D890,
     0x2AD4DF9, 0x2A5740E, 0x2BD1613, 0x285B33C),
)


def wall(n):
    """Initial sites from -n through -1, with the low bit at -n."""
    a, b, z = CLOCK, 0, 0
    for _ in range(n):
        z = (z << 1) | (a & 1)
        rotated = (a >> 1) | ((a & 1) << 13)
        a, b = rotated ^ (a | b), a
    return z


def seed(retry, a, b):
    spacer = (0xC7B406029C7 if retry else 0x17DAA96029C7) if a else 0xE3BC06029C7
    second = 24 if a else 21
    fuel = 0x1E5F68EC78 ^ (a << 32) ^ ((1-b) << second)
    return spacer | (fuel << 45)


def encode(retry, a, b):
    """A complete finite installation with the period-728 left background."""
    from research.general.rule30.rule30 import Row

    if not all(v in (0, 1) for v in (retry, a, b)):
        raise ValueError("expected a binary tuning and two input bits")
    exterior = f"{wall(729):0729b}"
    return Row(exterior[0]+f"{seed(retry, a, b):082b}"[::-1], -1, exterior[1:])



def step(z):
    return (z << 1) ^ (z | (z >> 1))


def covers(hot):
    """Derive the invariant by closing the two common entrance words."""
    width = 32 if hot else 13
    mask = (1 << width) - 1
    initial = 0xDACC9DC7 if hot else 0xAC6
    seen = set()
    work = [(0, initial)]
    while work:
        p, z = work.pop()
        if (p, z) in seen:
            continue
        seen.add((p, z))
        assert z % (1 << (26 if hot else 8)) == FIXED[hot][p]
        west = (CLOCK >> p) & 1
        assert west or not z & 1
        if hot:
            assert ((z >> 5) % (1 << 19) == SIGNAL) == (p == 9)
        else:
            assert (z >> 5) & 255 != SIGNAL & 255
        for high in (0, 1):
            x = west | (z << 1) | (high << (width + 1))
            work.append(((p+1) % 14, (step(x) >> 1) & mask))
    return seen


def replay(retry, a, b, hot, lock, edit=None):
    stop = lock + 70
    zero = stop + 3
    x = wall(zero) | (seed(retry, a, b) << zero)
    reports = []
    available = covers(hot)
    for t in range(stop):
        if edit is not None and t == edit[0]:
            x ^= 1 << (zero + edit[1])
        z = x >> zero
        assert (x >> (zero-1)) & 1 == (CLOCK >> (t % 14)) & 1
        if (z >> 5) % (1 << 19) == SIGNAL:
            reports.append(t)
        if t >= lock:
            assert (t % 14, z % (1 << (32 if hot else 13))) in available
        if t >= lock and t % 14 == 0:
            assert z & 1 == hot
        x = step(x)
    expected = list(range(lock + 9, stop, 14)) if hot else []
    assert reports == expected
    name = "retry" if retry else "generated"
    print(name, f"{a}{b}", "ordinary" if edit is None else f"flip{edit}",
          "lock", lock, "value", hot, "reports", reports)


def main():
    print("closed sets", *(len(covers(h)) for h in range(2)))
    assert len({seed(r, a, b) % (1 << 24) for r, a, b in product(range(2), repeat=3)}) == 1
    for r, a, b in product(range(2), repeat=3):
        replay(r, a, b, (r & a) | b, LOCKS[r][2*a+b])
    for a in range(2):
        replay(0, a, 1, 0, (322, 588)[a], ((6, 2)[a], (72, 71)[a]))
        replay(0, a, 1, 0, (4298, 4256)[a], ((790, 786)[a], 849))
    for b in range(2):
        replay(1, 1, b, 0, (364, 1078)[b], (0, 77))


if __name__ == "__main__":
    main()
