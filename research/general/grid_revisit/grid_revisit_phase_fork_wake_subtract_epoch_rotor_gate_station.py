"""Stationary 23-cell report controlled by a live Rule 30 borrow."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache, lru_cache

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate as gate
from research.general.lamp_stop.octave_half import cycle
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import pair
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse

MARKER = f"{0xD03A2:023b}"[::-1]
REST = 0x29904DA9EB125DF2A1D115485FA2CA1CD61B78C91EE9F49A096D4535E6225D
DELAYS = {"borrow": 1239, "enable": 2327, "reset": 1239}


def date(mode, laps):
    if mode not in DELAYS or laps < 0:
        raise ValueError("expected a known mode and nonnegative number of laps")
    return DELAYS[mode] + 4352*laps


def _seed(mode, bit):
    if mode == "enable":
        return gate.seed(8) ^ (2 if not bit else 0)
    return gate.seed(4 if bit else 5)


@cache
def _east():
    plate, clock = gate.rotor.epoch.table.receiver()
    body, _ = cycle(REST, 246, [pair(i) for i in range(34)], 34)
    periodic = "".join(f"{body[(19+10*i) % 34]:0246b}"[::-1] for i in range(17))
    return f"{plate[25]:0272b}"[::-1], periodic, clock[25:]+clock[:25]


@cache
def _quiet():
    """The continuation immediately before a silent passage, sites −9308 to −3."""
    if not EXE.is_file():
        raise RuntimeError("build orbit_fast for the reset installation")
    _, (word,) = sample(install("enable", 0, 0), [(2324, -9308, 9306)])
    return word


@lru_cache(maxsize=12)
def _west(mode, laps):
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin for the stationary installation")
    pulse = date(mode, laps)
    if mode == "reset":
        pulse -= 3
        terminal = _quiet()
    else:
        terminal = "1"
    # Ordinary modes prewind on the silent input independently of the input bit.
    # Reset instead prewinds the active word to an exact silent continuation.
    _, border = cycle(_seed(mode, mode == "reset"), 22, _east()[2], 4352)
    clock = "".join(map(str, border))
    return _inverse(terminal, pulse, (clock*(1+pulse//4352))[:pulse])


def install(mode, bit, laps=0):
    """Only borrow and enable offer two initial inputs. Reset always runs 4."""
    t = date(mode, laps)
    if bit not in (0, 1) or (mode == "reset" and not bit):
        raise ValueError("expected a bit, fixed to 1 in reset mode")
    plate, period, _ = _east()
    cap = _west(mode, laps)
    seed = _seed(mode, bit)
    return Row(cap+f"{seed:022b}"[::-1]+plate, 1-t-len(cap), "01", period)


@dataclass(frozen=True)
class Report:
    engine: str
    date: int
    at_turn: int
    flag: int
    following_high: int
    hits: tuple[int, ...]


def replay(mode="borrow", bit=1, laps=0, *, flip=False, extra=272, backend="auto"):
    """Check every tick at sites 0 through 22, including before the chosen lap.

    The optional diagnostic flips the one cell at site −1 at time T−3.
    Both the flag and the turn record are sampled before that edit.
    """
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    if extra < 0:
        raise ValueError("negative observation interval")
    row = install(mode, bit, laps)
    t = date(mode, laps)
    turn = (t-151, -150, 22)
    flag = (t-3, -1, 1)
    high = (t+121, 122, 1)
    watches = [(i, 0, 23) for i in range(t+max(extra, 121)+1)]
    windows = sorted([turn, flag, high]+watches)
    engine, data = sample(row, windows, backend, flip=flag[:2] if flip else None)
    seen = dict(zip(windows, data, strict=True))
    word = int(seen[turn][::-1], 2)
    value = 8*(word & 1)+gate.rotor.value(word >> 4)
    hits = tuple(q[0] for q in watches if seen[q] == MARKER)
    return Report(engine, t, value, int(seen[flag]), int(seen[high]), hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=DELAYS)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("--laps", type=int, default=0)
    parser.add_argument("--flip", action="store_true", help="diagnostic change to the live borrow")
    parser.add_argument("--extra", type=int, default=272, help="additional ticks, at least 121")
    args = parser.parse_args()
    print(replay(args.mode, args.bit, args.laps, flip=args.flip, extra=args.extra))
