"""Common public alarm times for independently prepared Flare receivers.

The public date determines when to look. It does not choose the moving
appointment or construct the western strip. The private date disclosed
by the moving observer still encodes the answer.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.compass.tally.compass_tally import Board, calibration
from research.flare.pin.flare_pin import KEY, place, prepare, step
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def deadline(horizon):
    return 28+286*(horizon+1)


def contact(horizon, tick):
    if not 0 <= tick <= horizon or tick % 26 != 1:
        raise ValueError("contact must be in range and have time 1 modulo 26")
    return 15+143*(horizon+1)-tick//2


def mount(z, horizon, tick):
    """Translate the pin installation by an integral number of periods."""
    a = contact(horizon, tick)
    if (a-place(tick)) % 143 or a < 32*tick+22 or tick+2*a-3 != deadline(horizon):
        raise AssertionError("misaligned station")
    x = prepare(z, tick)
    return Row(x.data, x.start+a-place(tick), x.left, x.right)


@dataclass(frozen=True)
class Check:
    tick: int
    site: int
    bit: int
    through: int
    report: int | None
    flipped: int | None
    backend: str


def run(z, horizon, tick, backend="auto"):
    x = mount(z, horizon, tick)
    a = contact(horizon, tick)
    y = z
    for _ in range(tick):
        y = step(y)
    name, (cells,) = sample(x, [(tick, a-9, 17)], backend)
    if cells != KEY + f"{y & 255:08b}"[::-1]:
        raise AssertionError(("incorrect aperture", cells))
    through = deadline(horizon)
    _, report = first(x, "00", through, name, site=2, vertical=True)
    _, flipped = first(x, "00", through, name, site=2, vertical=True, flip=(tick, a))
    high = y & 1
    if (report, flipped) != ((through, None) if high else (None, through)):
        raise AssertionError(("incorrect detector", report, flipped))
    return Check(tick, a, high, through, report, flipped, name)


def opening(raw, empty=False, retry=0):
    """The first command on a small Penta short-header tape."""
    if len(binary(raw)) > 1 or retry < 0:
        raise ValueError("expected at most one bit and a nonnegative retry")
    q = Board(0, "0"+raw+"0")
    d = q.distance(2 if empty else 1)
    delay = 1 if empty and calibration(q.header, d, q.P*2+1) else 3
    age = 1+body(raw)+delay
    k = next(i for i in range(retry, retry+13) if not (age+8*i) % 13)
    t = q.P*(age+8*k)+1
    if not empty:
        decoded = ((t-1)//q.P) % 8
        if (decoded == 2, decoded == 4) != (raw == "1", raw == ""):
            raise AssertionError("unexpected private timestamp")
    return int(q.header[::-1], 2) << d, t


def replay(raw, empty, horizon, backend="auto"):
    z, t = opening(raw, empty)
    reading = run(z, horizon, t, backend)
    if reading.bit != (not raw if empty else raw == "1"):
        raise AssertionError("incorrect command")
    return reading


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--tapes", action="store_true", help="larger replay on Penta tape bits")
    args = cli.parse_args()
    if args.tapes:
        for w, e in [("", False), ("1", False), ("", True)]:
            print(f"{w=!r} {'empty' if e else 'head'}", replay(w, e, 3329, args.backend), flush=True)
    else:
        for t in range(1, 106, 26):
            for z in (0b101011011111, 0b101011011110):
                print(run(z, 105, t, args.backend))


if __name__ == "__main__":
    main()
