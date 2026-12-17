"""Forecast site 3's first break from a sliding 34-row sample."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.quick_stop.free.quick_stop_free import EARLY, LATE, choose, install, verify
from research.quick_stop.free_fresh.quick_stop_free_fresh import pull


def forecast(word):
    """Word packs sites 21 through 29, with 21 the low bit."""
    if not 0 <= word < 512:
        raise ValueError("expected nine bits")
    if word & 0x1CC != 0x10C:
        return None
    return 125 if word & 16 else 39


def read(block):
    """Return the incoming operand or None. The argument has no date."""
    if len(block) != 34 or any(len(row) < 30 for row in block):
        raise ValueError("expected 34 rows covering at least sites 0 through 29")
    if ("".join(row[3] for row in block[:4]) != "1010"
            or "".join(block[-i-1][3] for i in (5, 4, 1)) != "110"
            or "".join(block[-i-1][20] for i in (25, 17, 6)) != "011"):
        return None
    return forecast(int(block[-1][21:30][::-1], 2))


def mask(test):
    """Lift a nine-bit condition to a window of thirteen sites."""
    v = sum(1 << x for x in range(512) if test(x))
    for i in range(9, 13):
        v |= v << (1 << i)
    return v


def validate():
    """Check the three preceding misses and all seven vetoes with a free east."""
    misses = mask(lambda z: not choose(z % 128))

    def back(v):
        for i in reversed(range(11)):
            v = pull(v, 13, 0x66F >> i & 1)
        return v & misses

    for value in (None, 39, 125):
        target = mask(lambda z: (z % 128 if choose(z % 128) else None) == value)
        bad = back(target) & mask(lambda z: forecast(z) != value)
        for _ in range(3):
            bad = back(bad)
        assert bad == 0
    edits = mask(lambda z: z % 64 in (15, 63) and z >> 6 != 4)
    assert edits & ~misses == 0
    assert edits & back(mask(lambda z: bool(choose(z % 128)))) == 0


@dataclass(frozen=True)
class Reading:
    warning: int | None
    operand: int | None
    stop: int | None


def observe(rows):
    """All complete windows, including a possible warning near the end."""
    return [(t, v) for t in range(33, len(rows))
            if (v := read(rows[t-33:t+1])) is not None]


def replay(x=None, cycles=140, backend="auto", *, veto=False):
    if x is None:
        x = install(LATE)
    if cycles < 1:
        raise ValueError("expected at least one cycle")
    windows = [(t, 0, 30) for t in range(11*cycles)]
    engine, rows = sample(x, windows, backend)
    check = verify(engine, rows)
    warnings = observe(rows)
    assert len(warnings) <= 1
    if not warnings:
        assert check.stop is None or check.stop < 76
        return Reading(None, None, check.stop)
    t, op = warnings[0]
    assert int(rows[t][21:30][::-1], 2) == (271 if op == 39 else 319)
    if t+11 < len(rows):
        assert int(rows[t+11][21:28][::-1], 2) == op == check.operand
    assert check.stop == (t+43 if t+43 < len(rows) else None)
    if veto:
        for q in range(8):
            flips = [(t, 27+j) for j in range(3) if (q ^ 4) >> j & 1]
            _, rhythm = sample(x, [(u, 3, 1) for u in range(t, t+54)],
                               backend, flips=flips)
            assert rhythm[43] == str(int(q == 4))
            if q != 4:
                assert all(b == EARLY[i % 11] for i, b in enumerate(rhythm))
    return Reading(t, op, check.stop)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=lambda x: int(x, 0), default=LATE)
    parser.add_argument("--cycles", type=int, default=140)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--veto", action="store_true")
    args = parser.parse_args()
    validate()
    print(replay(install(args.seed), args.cycles, args.backend, veto=args.veto))


if __name__ == "__main__":
    main()
