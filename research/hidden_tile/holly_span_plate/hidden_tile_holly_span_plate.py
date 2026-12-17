"""Test the single-word Span detectors and optional one-cell diagnostics."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, SENSOR, VERTICAL, positions
from research.hidden_tile.holly_span.hidden_tile_holly_span import TABLES, controls, source
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ADMIT, PIN, tape
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LEFT = -209787
WIDTH = 209305
DURATION = 208938


def board(logical, program, backend):
    y = tape(program, backend)
    return Row(y+packet(logical ^ 4), -len(y))


@lru_cache(maxsize=3)
def reference(backend):
    row = board(0, TABLES[:4], backend)
    pts = [(ANCHOR, LEFT, WIDTH)]
    pts.extend((ANCHOR+u, SENSOR, 1) for u in range(DURATION))
    _, (spatial, *temporal) = sample(row, pts, backend)
    return spatial, "".join(temporal)


@dataclass(frozen=True)
class Trace:
    backend: str
    released: str
    ordinary: tuple
    plates: tuple
    columns: tuple


def replay(bits, older="", extra=4, *, flip=None, backend="auto"):
    """Scan every complete temporal window. Check the spatial word at
    all candidate starts in the same range, including false short hits.

    A diagnostic flip changes one of the three original admissions.
    Its checks of the resulting tape begin at the release turn.
    """
    if len(bits) != 3 or set(bits)-{"0", "1"} or extra < 4:
        raise ValueError("expected three initial bits and at least four extra turns")
    if flip is not None and flip not in range(3):
        raise ValueError("flip must select an initial admission")
    program = controls(older, extra)
    row = board(int(bits, 2) ^ 1, program, backend)
    edit = None if flip is None else (flip*PERIOD+ADMIT, PIN)
    target = bits if flip is None else f"{int(bits, 2) ^ (4 >> flip):03b}"
    drain = 3+6*len(older)
    spatial, temporal = reference(backend)
    last = (len(program)-4)*PERIOD+ANCHOR
    points = [(k*PERIOD+ANCHOR, LEFT, WIDTH) for k in range(len(program)-3)]
    points.append((drain*PERIOD, 0, 11))
    points.extend((t, SENSOR, 1) for t in range(last+DURATION))
    points.sort(key=lambda p: p[0])
    actual, data = sample(row, points, backend, flip=edit)
    sensor = "".join(v for (_, x, _), v in zip(points, data) if x == SENSOR)
    panels = {t: v for (t, x, _), v in zip(points, data) if x == LEFT}
    release, = [v for (_, x, _), v in zip(points, data) if x == 0]
    if not release.startswith(packet(int(target, 2) ^ 4)):
        raise AssertionError(("packet", target, release))
    ordinary = tuple(t for t in positions(sensor, VERTICAL) if t <= last)
    plates = tuple(t for t, p in panels.items() if p == spatial)
    columns = tuple(positions(sensor, temporal))
    if flip is None and set(ordinary)-panels.keys():
        raise AssertionError(("unexpected short word", ordinary))
    tapes = source(target, older, len(program))
    for t in plates+columns:
        k, r = divmod(t, PERIOD)
        if flip is not None and k < drain:
            continue
        if r != ANCHOR or tapes[k]:
            raise AssertionError(("unexpected report", t, tapes[k]))
    for k in range(drain, len(program)-3, 6):
        t = k*PERIOD+ANCHOR
        if not tapes[k] and (t not in columns or t not in plates):
            raise AssertionError(("missed phase-zero report", t))
    return Trace(actual, target, ordinary, plates, columns)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("older", nargs="?", default="")
    parser.add_argument("--extra", type=int, default=4)
    parser.add_argument("--flip", type=int, choices=range(3))
    args = parser.parse_args()
    try:
        r = replay(args.bits, args.older, args.extra, flip=args.flip)
    except ValueError as e:
        parser.error(str(e))
    print(r.backend, "release", r.released)
    print("short candidates", r.ordinary)
    print("spatial starts", r.plates)
    print("vertical starts", r.columns)


if __name__ == "__main__":
    main()
