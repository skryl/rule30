"""Replay two X-decrements on one initial bitmap with a causal survivor.

The native runner follows the detector's one-cell contact by default.
The longer --alarm run also samples the stationary detector near its
report date. The proof of the all-time statement is in Lean.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.lamp_stop.bank import encode, table
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.hidden_tile.turn.hidden_tile_turn import MARKER


def bitmap(x, before, width):
    if x < 1 or before < 0 or width <= before or x >= (width-before).bit_length():
        raise ValueError("require X > 0, prefix >= 0 and room for 2^X markers")
    return ("0"*before + "1"*(1 << x)).ljust(width, "0")


def program(bits):
    """Compile each initial marker separately. No scan or parity is precomputed."""
    if set(bits) - {"0", "1"}:
        raise ValueError("expected a binary bitmap")
    copy = table(lambda lo, hi: encode(lo, hi ^ lo))
    toggle = table(lambda lo, hi: encode(not lo, hi))
    idle = table(encode)
    judge = table(lambda lo, hi: int(not lo and hi))
    library = wheel.library()
    cells = {"0": library[copy]*2, "1": library[toggle]+library[copy]}
    return "".join(cells[b] for b in bits)+library[idle]+library[judge]


@dataclass(frozen=True)
class Report:
    engine: str
    bitmap: str
    survivors: str
    flip: tuple[int, int]
    store: tuple[int, int, str, str]
    pair: tuple[int, int, str, str]
    contact: tuple[int, int, str, str]
    date: int
    markers: tuple[tuple[int, ...], tuple[int, ...]] | None


def replay(x, *, before=0, width=4, erase=0, alarm=False, backend="auto"):
    """Erase the specified zero-based surviving X marker in a separate run."""
    bits = bitmap(x, before, width)
    if not 0 <= erase < 1 << (x-1):
        raise ValueError("erasure must select a retained marker")
    if not EXE.is_file() or not PIN.is_file():
        raise RuntimeError("build orbit_fast and hidden_tile_pin first")
    ops = program(bits)
    row, dock = wheel.install(3, len(ops), alarm=alarm, program=ops)

    def position(i):
        return wheel.origin(dock.deadline, len(ops)-8*i)

    cells = [(21176*(2*j)+16838, position(2*j)-5935, 1) for j in range(width)]
    store = 21176*(2*width)+64, position(2*width)+1, 1
    pair = 21176*(2*width+1)+35, position(2*width+1)+33, 2
    contact = dock.deadline, dock.port, 1
    windows = [*cells, store, pair, contact]
    if alarm:
        windows.extend((t, -194, len(MARKER)) for t in range(dock.date-1, dock.date+2))

    flip = cells[before+2*erase][:2]
    expected = ("0"*before + "10"*(1 << (x-1))).ljust(width, "0")

    def trace(edited):
        engine, values = sample(row, windows, backend, flip=flip if edited else None)
        # sample records the edited cell just before complementing it.
        survivors = "".join(values[:width])
        stored, result, inlet, *alarms = values[width:]
        high = (x == 1) ^ edited
        if (survivors, stored, result, inlet) != (
                expected, str(int(high)), str(int(high))+"0", str(int(not high))):
            raise AssertionError((edited, survivors, stored, result, inlet))
        hits = tuple(dock.date-1+i for i, v in enumerate(alarms) if v == MARKER)
        if alarm and hits != ((dock.date,) if high else ()):
            raise AssertionError(("unexpected detector", hits))
        return engine, survivors, stored, result, inlet, hits

    name, survivors, a, b, c, hits = trace(False)
    _, _, d, e, f, others = trace(True)
    return Report(name, bits, survivors, flip, (*store[:2], a, d), (*pair[:2], b, e),
                  (*contact[:2], c, f), dock.date, (hits, others) if alarm else None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--before", type=int, default=0)
    parser.add_argument("--width", type=int, default=4)
    parser.add_argument("--erase", type=int, default=0)
    parser.add_argument("--alarm", action="store_true")
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
