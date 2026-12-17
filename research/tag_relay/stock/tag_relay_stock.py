"""Fixed-background finite Holly programs and the sharp three-cycle permit bound."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import compile_table, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    ARRIVE, DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock,
)
from research.hidden_tile.holly_serial.hidden_tile_holly_serial import FINAL, START, WEST, WORD, left, terminal
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, TAPES, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay.permit.tag_relay_permit import CONTACT, SITE, commands, script, source


def table(f):
    """The 799 raw opcodes for a single ordinary Holly map, including LAND."""
    g = tuple(f[ARRIVE.index(i)] for i in range(8))
    return LAND + tuple(op for qs, _ in compile_table(g) for op in qs)


@lru_cache(maxsize=3)
def _strip(cards, backend, full):
    n = len(cards)
    end = n*PERIOD+ANCHOR
    # One extra period checked at the outer edge of every full plate.
    width = -left(n)+101 if full else end+len(WORD)+202-SENSOR
    y = terminal(width-PERIOD*n, backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    for qs in reversed(cards):
        if len(qs) != 792+len(LAND) or qs[:len(LAND)] != LAND:
            raise ValueError("expected a complete Holly return")
        y = load(qs, y, backend)
        y = preload(y, 314, clock(), backend)
        y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
        y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
        y = load(SEND, y+"0"*1280, backend)
    if len(y) != width:
        raise AssertionError("incorrect western patch length")
    if full and y[:101] != WEST[::-1]:
        raise AssertionError("stock phase mismatch")
    return y[101:] if full else y


def assemble(cards, state, backend="auto", *, full=True):
    """Complete stock plate by default. Use full=False inside the observed cone."""
    if state not in range(8):
        raise ValueError("the initial state must fit three bits")
    y = _strip(tuple(cards), backend, full)
    return Row(y+packet(state).ljust(11, "0"), -len(y), WEST, "0")


@dataclass(frozen=True)
class Trace:
    backend: str
    states: tuple[int, ...]
    readings: tuple[str, ...]
    sensor: str
    marks: tuple[int, ...]
    alarms: tuple[int, ...]


def observe(row, n, points, backend="auto", *, flip=None):
    """Check both detectors through the terminal release on one physical orbit."""
    end = n*PERIOD+ANCHOR
    stop = end+len(WORD)+202
    # Use one chronological stream for all windows. Interventions in sample
    # take effect just after all samples of the edited tick are collected.
    windows = [(t, SENSOR, 1) for t in range(stop)]
    for k in range(n+1):
        windows.extend(((k*PERIOD, 0, 11), (k*PERIOD+ANCHOR, START, len(FINAL))))
    windows.extend(points)
    windows.sort(key=lambda w: w[0])
    name, samples = sample(row, windows, backend, flip=flip)
    column = "".join(v for (_, x, _), v in zip(windows, samples) if x == SENSOR)
    cells = {w: v for w, v in zip(windows, samples) if w[1] != SENSOR}
    states = []
    for k in range(n+1):
        base = k*PERIOD
        value = cells[base, 0, 11]
        i = int(value[4]+value[6:8], 2)
        if not value.startswith(packet(i)):
            raise AssertionError(("bad packet", k, value))
        states.append(i)
        panel = cells[base+ANCHOR, START, len(FINAL)]
        if panel.endswith(SPATIAL) != (i == 4) or int(column[base+MARK]) != (i != 4):
            raise AssertionError(("mark", k))
        if (panel == FINAL) != (k == n and i == 4):
            raise AssertionError(("terminal", k))
    marks = tuple(positions(column, VERTICAL))
    alarms = tuple(positions(column, WORD))
    if marks != tuple(k*PERIOD+ANCHOR for k, i in enumerate(states) if i == 4):
        raise AssertionError(("vertical marks", marks))
    if alarms != ((end,) if states[-1] == 4 else ()):
        raise AssertionError(("vertical terminal", alarms))
    if column[end+327:-101] != column[end+428:]:
        raise AssertionError("missing period-101 recovery")
    return Trace(name, tuple(states), tuple(cells[w] for w in points), column, marks, alarms)


def count(appendants, extra):
    if not appendants or extra < 0:
        raise ValueError("expected a nonempty table and nonnegative padding")
    return 3*len(appendants)+extra


def board(appendants, initial, extra=0, *, backend="auto", full=True):
    """No source updates are performed here, including when the input overflows."""
    n = count(appendants, extra)
    cards = tuple(commands(a) for a in script(appendants, n))
    return assemble(cards, TAPES.index(initial), backend, full=full)


def replay(appendants, initial, extra=0, *, backend="auto", full=False, flip=None):
    n = count(appendants, extra)
    if flip is not None and flip not in range(n):
        raise ValueError("select an in-range permit")
    row = board(appendants, initial, extra, backend=backend, full=full)
    edit = None if flip is None else (PERIOD*flip+CONTACT, SITE)
    points = tuple((k*PERIOD+CONTACT, SITE, 1) for k in range(n))
    trace = observe(row, n, points, backend, flip=edit)
    expected = source(n, initial, appendants, flip=flip)
    if tuple(TAPES[i] for i in trace.states) != expected:
        raise AssertionError("source mismatch")
    if trace.readings != tuple((w+"0")[0] for w in expected[:-1]):
        raise AssertionError("permit mismatch")
    return trace


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    if args.size < 1:
        parser.error("expected a positive rule count")
    trace = replay(("1",)*(args.size-1)+("",), "111", full=args.full)
    print("tapes", " → ".join(TAPES[i] or "ε" for i in trace.states))
    print("empty marks", trace.marks)
    print("terminal alarm", trace.alarms)
