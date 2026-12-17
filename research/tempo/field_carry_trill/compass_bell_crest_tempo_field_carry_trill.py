"""Continue Chime at a moving two-tap reader on the fixed Coda orbit."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry_coda.compass_bell_crest_tempo_field_carry_coda import (
    PERIOD, STATION, chime, digits, install, tape,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def transfers(column):
    """Detect the end of the stationary stream from this one column alone."""
    b = None
    for i, (a, c) in enumerate(zip(binary(column), column[303:])):
        if a != c:
            b = i
        if b is not None and i == b+PERIOD:
            yield b+(168036 if column[max(0, b-3)] != column[max(0, b-3)+303] else 167995)


def gate(bits):
    """Check all four tap interventions on the actual 27-cell neighborhood."""
    if len(bits) != 27 or bits[18] != "1":
        raise ValueError("expected the high-high phase with its full local neighborhood")

    def step(row):
        return [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]

    for e in (0, 1):
        for f in (0, 1):
            x = list(map(int, bits))
            x[18] ^= e
            x = step(x)
            if (x[14], x[8]) != (1, 1):
                raise AssertionError("missing second tap or mark")
            x[14] ^= f
            for j in range(4):
                y = 17-j
                header = "".join(str(x[y-i]) for i in (1, 3, 5, 6, 8))
                move = "".join(str(x[y-i]) for i in (0, 1, 2, 5))
                if (header in ("00000", "11101", "11110")) != (j == 3) or move == "1100":
                    raise AssertionError("incorrect launch after intervention")
                if j < 3:
                    x = step(x)
            if x[14] != 1 ^ e ^ f:
                raise AssertionError("incorrect return selector")
            if e != f:
                x = step(step(step(x)))
                if (x[10], x[4]) != (0, 0):
                    raise AssertionError("incorrect next lower contact")


def scan(band, start=8063):
    """Read raw cells with a cursor and a two-tick countdown."""
    x, pending = 8081, 0
    for t, row in enumerate(band):
        if pending:
            pending -= 1
            x += 1
            continue
        y = x-start
        if not 9 <= y < len(row):
            raise ValueError("cursor outside sampled band")
        if "".join(row[y-i] for i in (1, 3, 5, 6, 8)) in ("00000", "11101", "11110"):
            a = int(row[y])
            d = 1 if a else 3
            if t+d < len(band):
                b = int(band[t+d][y-4+d])
                flag = int(band[t+d][y-10+d])
                if a and b:
                    gate(row[y-18:y+9])
                yield t, x, a, d, b, flag
        if "".join(row[y-i] for i in (0, 1, 2, 5)) == "1100":
            x += 1
            pending = 2


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    start: int
    pairs: tuple
    flips: tuple


def replay(word, cycles=4, *, edit=None, backend="auto", full=False):
    if cycles < 1:
        raise ValueError("expected a positive number of cycles")
    controls = tape(tuple(digits(word)))
    n = len(controls)+1
    u = PERIOD*n+9184+168043
    stop = u+30*cycles
    row = install(controls, n+1, backend, stop=None if full else stop)
    live = chime.source(controls, n+1+3*cycles)
    flips = []
    change = 0
    if edit is not None:
        k, e, f = edit
        if not 0 <= k < n or e not in (0, 1) or f not in (0, 1):
            raise ValueError("expected a turn before the final one and two Boolean switches")
        t = PERIOD*k+8614
        if e:
            flips.append((t, -8577))
        if f:
            d = 1 if live[k][1] else 3
            flips.append((t+d, -8581+d))
        change = e ^ f
    windows = [(t, STATION, 1) for t in range(u)]
    for t in range(u, stop):
        windows.extend(((t, STATION, 1), (t, 8063, 27+3*cycles)))
    mode, samples = sample(row, windows, backend, flips=flips)
    column = "".join(samples[:u]+samples[u::2])
    starts = tuple(transfers(column))
    if starts != (u,):
        raise AssertionError(("wrong transfer", starts, u))
    pairs = tuple(scan(samples[u+1::2]))
    expected = []
    for j, (_, a, b) in enumerate(live[n+1:]):
        a ^= change
        phase = j % 3
        expected.append((30*(j//3)+(4, 11, 15)[phase], 8081+3*(j//3),
                         a, 1 if a else 3, b, a & b))
    if pairs != tuple(expected):
        raise AssertionError(("wrong live observations", pairs, expected))
    return Result(mode, len(row.data), starts[0], pairs, tuple(flips))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--cycles", type=int, default=4)
    cli.add_argument("--edit", type=int, nargs=3, metavar=("TURN", "FIRST", "SECOND"))
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.word, args.cycles, edit=args.edit, full=args.full, backend=args.backend))
