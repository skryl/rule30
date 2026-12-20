"""A fixed Rule 30 alarm with a one-cell input and arbitrarily late report."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo as echo
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PERIOD = 1896
MARK = f"{0x16a0a90:025b}"[::-1]
GAIN = "0100100000"


def pin(m):
    if m < 0:
        raise ValueError("expected a nonnegative delay")
    return 1014+1064*m


def reference(m=None, backend="auto"):
    """Echo's countdown with m full beats, or the unbroken clock for None."""
    if m is not None:
        return echo.install(7*m, backend)
    return Row(echo.field("0000")[::-1], -35, echo.STOCK, echo.toggle.install().right)


def pair(m, bit):
    """Two rows differing only at pin(m). Neither exterior depends on the input."""
    pin(m)
    if bit not in (0, 1):
        raise ValueError("expected one binary input")
    gate = echo.field("10011")
    data = (echo.field("0"*((9+4*m) % 10)) + str(int(bit)) + gate[1:] +
            echo.field(GAIN*(4+7*m)+echo.TERMINATOR))
    return Row(data[::-1], -35, echo.STOCK, echo.toggle.install().right)


class Replay(NamedTuple):
    engine: str
    beats: str
    alarms: tuple[int, ...]


def trace(row, cycles, backend="auto", *, flip=None):
    """Read every tick up to the first possible missed beat. No feedback."""
    if cycles < 0:
        raise ValueError("expected a nonnegative number of cycles")
    return sample(row, ((t, -795, 32) for t in range(PERIOD*cycles+1445)), backend,
                  flip=flip)


def observe(row, cycles, backend="auto", *, flip=None):
    engine, words = trace(row, cycles, backend, flip=flip)
    return Replay(engine, "".join(w[-1] for w in words[1444::PERIOD]),
                  tuple(t for t, w in enumerate(words) if w.startswith(MARK)))


def displace(row):
    """Keep the detector at −795 while putting the diagnostic input at −5."""
    return Row(row.data, row.start+584, row.left, row.right)


def late(row, beat, backend="auto", *, intervene=False):
    """Sample an ordinary orbit or a diagnostic copy with a single changed bit."""
    if beat < 0:
        raise ValueError("expected a nonnegative beat")
    t = PERIOD*beat
    writes = (t, -5) if intervene else None
    windows = [(u, -795, 25) for u in range(t+1489)]
    windows.insert(t, (t, -5, 1))
    engine, words = sample(displace(row), windows, backend, flip=writes)
    high = words.pop(t)
    return engine, high, tuple(u for u, w in enumerate(words) if w == MARK)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, help="allow m+1 complete beats")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--late", action="store_true", help="also intervene on beat m")
    args = parser.parse_args()
    print("input site", pin(args.m), "detector sites -795 through -771")
    for b in range(2):
        result = observe(pair(args.m, b), args.m+1, args.backend)
        print(result.engine, "input", b, "site -764", result.beats,
              "alarm ticks in sample", result.alarms)
    if args.late:
        for intervene in (False, True):
            name, bit, hits = late(reference(), args.m, args.backend, intervene=intervene)
            print(name, "at", PERIOD*args.m, "site -5 reads", bit,
                  "forced low" if intervene else "unchanged", "alarm ticks in sample", hits)


if __name__ == "__main__":
    main()
