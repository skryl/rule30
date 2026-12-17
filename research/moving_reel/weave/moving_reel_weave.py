"""Bobbin high-position writes and repeated Cascade comparator contacts."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit, upper
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import Interval, field, start, times
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal, tags
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
from research.moving_reel.bead.moving_reel_bead import nest, pop
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def cells(x, y):
    if len(x) != len(y) or set(x+y)-{"0", "1"}:
        raise ValueError("expected equal-length binary strings")
    return tuple(zip(map(int, x), map(int, y)))


def halves(u):
    """Both sides of the live register, with the innermost guards last."""
    left = right = ""
    for a, b in reversed(u):
        for k in (1, 2):
            width = 4 + k*a + k*b
            left = nest(left, 1) + "3"*width
            right = "3"*(10-width) + nest(right, 1)
    return left, right


def records(x, y):
    left, right = halves(cells(x, y))
    return tags(left) + "000010"*5 + tags(right) + "0000"


def trace(x, y):
    """Use literal Bobbin appends until blank or two alternating live sweeps."""
    u = cells(x, y)
    tape = load(records(x, y))
    rounds = []
    live = True
    for gen, (t, word, state) in enumerate(literal(tape, 2*len(u)+4)):
        if not word:
            return tuple(rounds), t
        if gen < 2:
            continue
        n, k = divmod(gen-2, 2)
        if n == len(u):
            if live and state.write == 0 and state.ones == (1,)*5:
                return tuple(rounds), None
            continue
        if not live:
            continue
        a, b = u[n]
        if k == 0:
            put = pop(t, word, len(halves(u[n:])[0]))
            if put.residue != 1 or put.write != (4+2*a+2*b) % 5:
                raise AssertionError("wrong initial write")
        else:
            index = len(nest(halves(u[n+1:])[0], 1)) + 4+a+b
            read = pop(t, word, index)
            if put.appended != (read.residue,) or read.write != (4+a+b) % 5:
                raise AssertionError("selector was lost")
            if read.appended not in ((), (1,)):
                raise AssertionError("invalid return")
            rounds.append((put, read))
            live = bool(read.appended)
    raise AssertionError("no terminal certificate")


def encode(x, y, *, full=False):
    """Assemble every probe before any decisions. Both widths depend only on length."""
    u = cells(x, y)
    slots = [Interval(13*n+2, a+b, 1) for n, (a, b) in enumerate(u)]
    slots.append(Interval(13*len(u)+2, 0, 1))
    timeline = times(0, slots)
    lo = start(timeline[-1]) if full else -timeline[-1]-154
    wall = "".join(str(bit(11+lo-j)) for j in range(143))
    return Row(field(0, timeline, lo)+upper(1), lo, wall)


@dataclass(frozen=True)
class Trial:
    backend: str
    residues: tuple
    first: int | None
    through: int
    switched: int | None
    vetoed: int | None


def replay(x, y, backend="auto", *, source=False, full=False):
    """Replay every tick. The optional source check expands exponentially."""
    row = encode(x, y, full=full)
    through = 457 + 143*(len(x)+1)
    name, report = first(row, "0011", through, backend, site=-2)
    windows = [(446+143*n+dt, site, 1) for n in range(len(x))
               for dt, site in ((0, 5), (11, 4))]
    pins = sample(row, windows, backend)[1] if windows else []
    residues = []
    for early, late in zip(pins[::2], pins[1::2]):
        if early == late == "1":
            raise AssertionError("inconsistent code")
        residues.append(1 if early == "1" else (3 if late == "1" else 0))
        if late == "1":
            break
    probes, expected = [], []
    for n, residue in enumerate(residues):
        m = 446 + 143*n
        a, b = int(x[n]), int(y[n])
        for d in range(11, 2, -1):
            probes.append((m-d, 4-d-11*(a+b), 1))
        expected.extend("010101" + {0: "100", 1: "101", 3: "010"}[residue])
    if probes and sample(row, probes, backend)[1] != expected:
        raise AssertionError("moving bit and fixed clock disagree")
    if source:
        actual, blank = trace(x, y)
        if [b.residue for _, b in actual] != residues or (blank is None) != (report is None):
            raise AssertionError("source and physical events disagree")
    mismatch = next((i for i, (a, b) in enumerate(cells(x, y)) if a != b), None)
    expected = None if mismatch is None else 477+143*mismatch
    if report != expected or (3 in residues) != (report is not None):
        raise AssertionError("wrong first hit")
    switched = veto = None
    if report is not None:
        switched = first(row, "0011", report, backend, site=-2, flip=(report-20, 4))[1]
        veto = first(row, "0011", report, backend, site=-2, flip=(report-20, 5))[1]
        if switched != report-3 or veto is not None:
            raise AssertionError("failed diagnostic")
    return Trial(name, tuple(residues), report, through, switched, veto)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x")
    parser.add_argument("y")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--source", action="store_true", help="expand the raw exponential source")
    parser.add_argument("--full", action="store_true", help="build the full exterior patch")
    args = parser.parse_args()
    print(replay(args.x, args.y, args.backend, source=args.source, full=args.full))
