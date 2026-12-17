"""An ordinary write and a reserved write arrive on site 3 beats 2 and 14."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import cover
from research.quick_stop.binary.quick_stop_binary import age
from research.quick_stop.free.quick_stop_free import EARLY, install, verify
from research.quick_stop.free_look.quick_stop_free_look import observe
from research.general.rule30.rule30 import Program

FIELDS = (224, 220, 219)
MODES = ("active", "zero", "loop")


def seed(mode="active"):
    if mode not in MODES:
        raise ValueError("unknown mode")
    return 0x3083260FD9E1924A5A8E | (mode == "zero") << 72 | (mode == "loop") << 79


def tape(mode):
    return str(1-(seed(mode) >> 72 & 1))


def header(mode):
    return "".join(str(seed(mode) >> j & 1) for j in range(76, 80))


def commands(mode, count=2):
    """The same two-tick moving reader from tick four in each mode."""
    if count < 0:
        raise ValueError("negative command count")
    h = header(mode)
    p = Program((h[:1], h[1:]))
    v = tape(mode)
    return tuple((4+2*(age(i, w)-age(0, v)), phase, w)
                 for i, (phase, w) in enumerate(p.states(v, count)))


def tap(mode, j):
    z = seed(mode) >> 40
    return 41+(evolve(z, 2 << j) ^ z).bit_length()-1


def phase(rows, t):
    """Read 1010 at the beginning of the preceding beat."""
    if not 11 <= t <= len(rows):
        raise ValueError("need the preceding eleven samples")
    return "".join(v[3] for v in rows[t-11:t-7]) == "1010"


def validate(backend="auto"):
    assert commands("active") == ((4, 0, "1"), (22, 1, "1"), (154, 0, "100"))
    assert commands("loop") == ((4, 0, "1"), (22, 1, "1"), (218, 0, "101"))
    assert commands("zero") == ((4, 0, "0"), (10, 1, ""))
    assert [tap("active", i) for i in range(1, 6)] == [73, 71, 70, 66, 65]
    assert [tap("loop", i) for i in range(1, 3)] == [75, 73]
    for mode in MODES:
        x = install(seed(mode))
        n = 4 if mode == "zero" else 22
        ts = [(4, 77, 3)] + ([(22, 93, 3)] if n == 22 else [])
        _, data = sample(x, ts, backend)
        assert data[0][0] == tape(mode)
        if mode != "zero":
            assert data[1][0] == "1"
        if mode == "loop":
            assert data[0][2] == "1" and data[1][2] == "0"
    x = install(seed())
    for digits in product("01", repeat=3):
        w = "".join(digits)
        t = 4+2*(age(2, w)-age(0, "1"))
        _, data = sample(x, [(u, 0, 4) for u in range(t)]+[(t, 65+t, 6)], backend)
        z = data[-1]
        assert (z[5]+z[1]+z[0] == "100") == (w == "100") == phase(data, t)


@dataclass(frozen=True)
class Result:
    mode: str
    changes: tuple[tuple[int, int], ...]
    received: str | None
    assigned: str | None
    warning: int | None
    stop: int | None
    quiet_from: int | None


def replay(mode="active", *, interrupt=False, miss=False, assign=None, backend="auto"):
    x = install(seed(mode))
    if assign is not None and (len(assign) != 3 or set(assign)-{"0", "1"}):
        raise ValueError("expected a three-bit assignment")
    if mode != "active" and (interrupt or miss or assign is not None):
        raise ValueError("the controls are for the active trajectory")
    if interrupt and (miss or assign is not None):
        raise ValueError("the initial writer inversion is tested in isolation")
    flips = [(4, 77)] if interrupt else ([(22, 93)] if miss else [])
    received = None
    if mode == "active" and not interrupt:
        _, at = sample(x, [(154, j, 1) for j in FIELDS], backend, flips=flips)
        received = "".join(at)
        assert received == ("000" if miss else "100")
        if assign is None:
            assign = received
        flips.extend((154, j) for j, a, b in zip(FIELDS, assign, received) if a != b)

    n = 11*100
    engine, rows = sample(x, [(t, 0, 36) for t in range(n)], backend, flips=flips)
    _, heads = sample(x, [(t, 77+t, 4) for t in range(4, n, 2)], backend, flips=flips)
    assert set(heads) == {header(mode)}
    result = verify(engine, rows)
    expected = (1022 if miss else 923) if assign == "100" else None
    assert result.stop == expected
    assert all(phase(rows, t) == (t % 11 == 0) for t in range(11, (expected or n)+1))
    assert observe(rows) == ([(expected-43, 125)] if expected else [])
    assert all(row[3] == EARLY[t % 11] for t, row in enumerate(rows[:expected]))
    if expected:
        assert phase(rows, 22) and phase(rows, 154)
        assert result.operand == 125 and result.launch*11 == expected-32
        quiet = None
    else:
        cap = cover(False)[0][1]
        quiet = next(t for t in range(0, n, 11) if int(rows[t][1:36][::-1], 2) in cap)
    return Result(mode, tuple(flips), received, assign,
                  expected-43 if expected else None, expected, quiet)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edits", action="store_true")
    args = parser.parse_args()
    validate(args.backend)
    for mode in MODES:
        print(mode, commands(mode))
        print(replay(mode, backend=args.backend))
    if args.edits:
        print(replay(interrupt=True, backend=args.backend))
        for miss in (False, True):
            for bits in product("01", repeat=3):
                print(replay(miss=miss, assign="".join(bits), backend=args.backend))


if __name__ == "__main__":
    main()
