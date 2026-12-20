"""Replay label 61 of the universal interpreter on four actual check symbols.

The short version simulates as far as the one-cell terminal contact. The
optional long version also builds the much larger one-shot detector.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.hidden_tile.turn.hidden_tile_turn import MARKER


def encode(low, high):
    return (1-int(low)) + 2*(1-int(high))


def table(function):
    return tuple(function(not (s & 1), not (s & 2)) for s in range(4))


def program(y):
    """X=1 and Y in {0,1}. Only the first request depends on Y."""
    if y not in (0, 1):
        raise ValueError("choose Y equal to 0 or 1")
    # Check for zero Y at the first cell. The high register stays low.
    requests = [table(lambda lo, hi: encode(lo ^ (i == 0 and y == 0), hi))
                for i in range(4)]
    # Low true chooses the stop label, so only the leading symbol
    # contributes an event. Low false chooses split with four active cells.
    replies = [table(lambda lo, hi: encode(lo, hi ^ (not lo or i == 0)))
               for i in range(4)]
    terminal = table(lambda lo, hi: int(lo))
    return "".join(wheel.library()[t] for t in requests + replies + [terminal])


@dataclass(frozen=True)
class Report:
    engine: str
    y: int
    broadcast: tuple[int, int, str]
    reread: tuple[int, int, str]
    edited_reread: str
    contact: tuple[int, int, str]
    edited_contact: str
    marker_tick: int
    markers: tuple[int, ...] | None
    edited_markers: tuple[int, ...] | None


def replay(y, *, alarm=False, backend="auto"):
    """The changed copy receives exactly one edit after reading the broadcast."""
    if not EXE.is_file() or not PIN.is_file():
        raise RuntimeError("build orbit_fast and hidden_tile_pin to replay this example")
    ops = program(y)
    row, dock = wheel.install(3, len(ops), alarm=alarm, program=ops)
    gate = 21176*4+117, wheel.origin(dock.deadline, 40)-3, 2
    end = 21176*8+35, wheel.origin(dock.deadline, 8)+33, 2
    contact = dock.deadline, dock.port, 1
    windows = [gate, end, contact]
    if alarm:
        windows.extend((r, -194, len(MARKER)) for r in range(dock.date-1, dock.date+2))

    def trace(edit):
        engine, values = sample(row, windows, backend, flip=gate[:2] if edit else None)
        g, pair, inlet, *samples = values
        selected = (1-y) ^ edit
        assert g == str(1-y)+"1"
        assert pair == str(selected)*2 and inlet == str(1-selected)
        hits = None
        if alarm:
            hits = tuple(dock.date+i-1 for i, bits in enumerate(samples) if bits == MARKER)
            assert hits == ((dock.date,) if selected else ())
        return engine, g, pair, inlet, hits

    name, g, pair, inlet, reports = trace(False)
    _, _, other, forced, changed = trace(True)
    return Report(name, y, (*gate[:2], g), (*end[:2], pair), other,
                  (*contact[:2], inlet), forced, dock.date, reports, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("y", type=int, choices=(0, 1))
    parser.add_argument("--alarm", action="store_true",
                        help="also build and run the costly 14,920,548-tick detector")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.y, alarm=args.alarm, backend=args.backend))
