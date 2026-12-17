"""Replay the earlier aperture in a running Octet slot.

Both ordinary runs start with stage 2 at slot 136. An optional diagnostic
flip at the aperture is separate from those ordinary Rule 30 runs.
"""

from argparse import ArgumentParser

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track_chime.octet import track_chime_octet as gate
from research.track_chime.octet import track_chime_octet_run as slot


EARLY = gate.ARRIVAL - 10
PIN = 284
STAGE = 2
INDEX = 136
LABEL = 5


def seed(bit):
    """Sites 29..115. Only site 115 depends on the input."""
    return word(584 | (int(bit) << 86), 87)


def gate_run(bit, *, diagnostic=False, backend="auto"):
    """Sample the wall, earlier aperture, literal contact and branch."""
    west = gate.issue(backend=backend)
    row = Row(west + word(PHASES[LABEL], WIDTHS[LABEL]) + seed(bit), -len(west))
    windows = [(EARLY, 266, 19), (gate.ARRIVAL, gate.PORT, 5),
               (gate.PERIOD, 0, max(WIDTHS))]
    flip = (EARLY, PIN) if diagnostic else None
    engine, (input_row, received, returned) = sample(row, windows, backend, flip=flip)
    # Sampling at EARLY precedes any requested diagnostic flip.
    if input_row != "01010110001" + "0111110" + str(int(bit)):
        raise AssertionError(("aperture", input_row))
    high = bool(bit) ^ diagnostic
    if received != "0110" + str(int(high)):
        raise AssertionError(("contact", received))
    label = gate.HIGH if high else gate.LOW
    if not returned.startswith(word(PHASES[label], WIDTHS[label])):
        raise AssertionError(("return", label, returned))
    return engine, input_row, received, label


def full(bit, *, backend="auto"):
    """The complete bridge and all sparse probes of the next alarm."""
    return slot.replay(INDEX, STAGE, seed(bit), backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include the million-tick native runs")
    args = parser.parse_args()
    for b in (0, 1):
        print("ordinary", b, gate_run(b))
        print("diagnostic", b, gate_run(b, diagnostic=True))
        if args.full:
            print("ordinary slot", b, full(b))
