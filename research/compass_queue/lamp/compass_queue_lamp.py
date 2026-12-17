"""Read a selected cyclic tag instruction at absolute Rule 30 site one.

The physical word is always 01000010. The compiler chooses one tap
and one capture strobe. Later Queue steps remain outside this test.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.quad.lamp.quad_lamp import SIGNAL, controller, inverse
from research.general.rule30.rule30 import Program, Row, binary

GUARD = 0x186FFFF9F


def digit(x, width):
    return f"{x:0{width}b}"[::-1]


def drive(x, ticks):
    for _ in range(ticks):
        yield x & 3
        x ^= x >> 1 | x >> 2


@dataclass(frozen=True)
class Trial:
    row: Row
    strobe: int
    tap: int
    cell: int
    capture: int
    landing: int
    extra: int
    raw: int


def prepare(program, word, k, u, extra=42):
    """Compute the exact finite initial cone for this replay.

    The full Lean installation extends the left side to a periodic
    exterior. The omitted cells are outside all replayed cones.
    """
    if min(k, u) < 0 or extra < 8:
        raise ValueError("nonnegative tap and capture, with at least eight extra ticks")
    q = Board(0, header(program))
    E = launch(0, word)
    d = q.P*u
    m = 5*(q.P*(E+u)+36)+34
    high = 6*m+27
    landing = d+36+10*m
    delay = q.distance(k)
    upper = evolve(int(q.header[::-1], 2) << delay, q.P*E+1)
    pulses = tuple(drive(upper, d))
    lower = controller(m, extra)
    lower = inverse(lower, 16, tuple(drive(GUARD, 16)))+digit(GUARD, 34)
    lower = inverse(lower, d, pulses)
    start = high-d-len(lower)
    if start != 1-landing-extra:
        raise AssertionError("wrong cone width")
    row = Row(lower+digit(upper, len(q.header)+delay), start)
    return Trial(row, u, -delay, high, d, landing, extra, evolve(upper, d) & 1)


def replay(trial, backend="auto", *, flip=False):
    """Read all ticks, the raw captured cell and the physical return mode."""
    d, x = trial.capture, trial.cell
    end = trial.landing+trial.extra
    windows = [(t, 1, 1) for t in range(end+1)]
    windows += [(d, x-34, 35), (d+16, x-18, 13)]
    windows.sort()
    used, bits = sample(trial.row, windows, backend, flip=(d, x) if flip else None)
    trace = "".join(s for s in bits if len(s) == 1)
    aperture, mode = [int(s[::-1], 2) for s in bits if len(s) > 1]
    if aperture != GUARD+(trial.raw << 34):
        raise AssertionError("capture mismatch")
    value = trial.raw ^ int(flip)
    if mode not in ((3613, 7709) if value else (4521,)):
        raise AssertionError(("incorrect mode", mode, value))
    hits = [i for i in range(len(trace)-7) if trace.startswith(SIGNAL, i)]
    expected = list(range(trial.landing+1, end-6, 17)) if value else []
    if hits != expected:
        raise AssertionError(("signal mismatch", hits[:5], expected[:5]))
    return used, mode, hits


def selected(program, word, leading, extra=42):
    """Inspect the first command after the specified zero prefix."""
    if leading < 0 or not binary(word).startswith("0"*leading):
        raise ValueError("missing zero prefix")
    k = 3*leading+1
    u = 3*((1 << (3*(leading+1)))-1)//7
    trial = prepare(program, word, k, u, extra)
    if trial.raw != int(word[leading:leading+1] == "1"):
        raise AssertionError("wrong cyclic tag head")
    return trial


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="")
    parser.add_argument("--word", default="1")
    parser.add_argument("--leading", type=int, default=0)
    parser.add_argument("--extra", type=int, default=42)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    trial = selected(program, args.word, args.leading, args.extra)
    print(f"Tap {trial.tap} at site {trial.cell}, tick {trial.capture}, bit {trial.raw}")
    print(f"Landing {trial.landing}, command {args.leading % len(program.rules)}")
    used, mode, hits = replay(trial, args.backend)
    print(f"{used} mode {mode}, observed word starts {hits}")
    if args.diagnostic:
        print("Diagnostic flip", replay(trial, args.backend, flip=True))
