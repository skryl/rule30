"""Pulse-driven addition on the low digits of a weighted count.

Only the launch weights, bit selector and panel determine board geometry.
Sampling times below are relative to the final group pulse, so this is a
timed arithmetic demonstration, not a fixed-site halt detector.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_digit as digit
from research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal import PULSE
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lookup import weighted
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Panel:
    word: int
    width: int
    # (Ticks after the complete quotient groups, receiver ray offset.)
    taps: tuple[tuple[int, int], ...]


ADD = Panel(0x681B1F3, 27, ((102, 11), (104, 13), (108, 19), (113, 26)))
INCREMENT = Panel(0x1E584AF3, 31, (
    (99, 5), (109, 20), (110, 24), (111, 26), (112, 28), (113, 30),
))


@lru_cache(maxsize=8)
def payload(panel, which):
    """A passive program. No pin values or computed outputs are used here."""
    if which not in (0, 1):
        raise ValueError("select input bit 0 or 1")
    start = (30, 42)[which]
    lead = ((PULSE[start:] + PULSE[:start])*11)[:digit.DELAY[which]]
    head = f"{(digit.LOW, digit.HIGH)[which]:0{digit.WIDTH[which]}b}"[::-1]
    return head + unscan(lead, f"{panel.word:0{panel.width}b}"[::-1])


def install(weights, panel=INCREMENT, which=0):
    return weighted.launch(tuple(weights), payload(panel, which))


def taps(launch, panel, which, count):
    t = launch.ticks + digit.DELAY[which] + 48*(count//4)
    n = launch.cut + digit.WIDTH[which]
    return [(t+d, t+d-(n+j), 1) for d, j in panel.taps]


def observe(weights, value, panel=INCREMENT, which=0, *, edit=None, backend="auto"):
    """Return literal cells, sampled immediately before any diagnostic edit.

    `edit` selects a tap to complement. The ordinary run never changes a cell.
    """
    launch = install(weights, panel, which)
    row = launch.row(value)
    count = sum(w*((value >> j) & 1) for j, w in enumerate(launch.weights))
    windows = taps(launch, panel, which, count)
    if edit is not None and edit not in range(len(windows)-1):
        raise ValueError("an edit must be before the last observation")
    flip = windows[edit][:2] if edit is not None else None
    used, values = sample(row, windows, backend, flip=flip)
    return used, tuple(map(int, values))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int, nargs="?", default=29)
    parser.add_argument("--which", type=int, choices=(0, 1), default=0)
    parser.add_argument("--weights", type=int, nargs="+", default=(1, 2, 4, 8, 16))
    parser.add_argument("--backend", default="auto")
    a = parser.parse_args()
    for title, panel in (("add", ADD), ("increment", INCREMENT)):
        board = install(a.weights, panel, a.which)
        count = sum(w*((a.value >> j) & 1) for j, w in enumerate(a.weights))
        used, cells = observe(a.weights, a.value, panel, a.which, backend=a.backend)
        _, changed = observe(a.weights, a.value, panel, a.which, edit=0, backend=a.backend)
        print(title, used, "pulses", count, "literal sites", board.pins)
        print("tick  site  original  flip at first contact")
        for (t, j, _), x, y in zip(taps(board, panel, a.which, count), cells, changed):
            print(f"{t:4d} {j:5d} {x:7d} {y:8d}")


if __name__ == "__main__":
    main()
