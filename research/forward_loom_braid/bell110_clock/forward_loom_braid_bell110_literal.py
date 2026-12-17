"""Read both short Bell110 Dock detectors and reproduce the Lean strip data."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from re import findall

from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_clock import SENSOR, START, WORD, hits
from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import PERIOD, board, tape
from research.general.orbits.orbits import sample

LEFT = -890
ROW_WORD = "1000011110110011101"
DATA = REPO_ROOT/"Rule30"/"ForwardLoomBraidBell110DockData.lean"


@dataclass(frozen=True)
class Check:
    backend: str
    starts_checked: int
    spatial: tuple[int, ...]
    vertical: tuple[int, ...]


def replay(laps=1, d=0, *, east="", right="0", backend="auto"):
    """Scan every row and every vertical start, including the final crossing."""
    if laps <= 0:
        raise ValueError("expected at least one lap")
    # Both light cones have the same western endpoint.
    row = board(laps, d, target=tape(1, backend=backend)[-881:],
                east=east, right=right, backend=backend)
    count = PERIOD*laps
    probes = [(t, LEFT, len(ROW_WORD)) for t in range(count)]
    probes += [(count+i, SENSOR, 1) for i in range(len(WORD)-1)]
    name, raw = sample(row, probes, backend=backend)
    spatial = tuple(t for t, cells in enumerate(raw[:count]) if cells == ROW_WORD)
    col = "".join(cells[SENSOR-LEFT] for cells in raw[:count])+"".join(raw[count:])
    vertical = hits(col)
    wanted = () if d else tuple(START+PERIOD*k for k in range(laps))
    if spatial != wanted or vertical != wanted:
        raise AssertionError((spatial, vertical, wanted))
    return Check(name, count, spatial, vertical)


def strip(backend="auto"):
    """Recreate the low-bit-first integers of the kernel-checked witness."""
    row = board(1, 1, target=tape(1, backend=backend)[-2000:], backend=backend)
    fixed = [(53420, -18399, 17522), (59206, -12613, 17522),
             (59520, -12299, 17098), (70941, -878, 60)]
    scan = [(t, SENSOR, 1) for t in range(53408, 70953)]
    probes = sorted(fixed+scan)
    _, raw = sample(row, probes, backend=backend)
    cells = dict(zip(probes, raw, strict=True))
    values = {key: int(cells[p][::-1], 2) for key, p in
              zip(("west", "panel", "landing", "finish"), fixed, strict=True)}
    values["samples"] = int("".join(cells[p] for p in reversed(scan)), 2)
    return values


def check_strip(backend="auto"):
    source = DATA.read_text(encoding="utf-8")
    expected = {key: int(value, 16) for key, value in
                findall(r"def (\w+) : Nat := (0x[0-9a-f]+)", source)}
    if strip(backend) != expected:
        raise AssertionError("Lean strip data differs from the raw orbit")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("laps", type=int, nargs="?", default=1)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--check-strip", action="store_true")
    args = parser.parse_args()
    if args.check_strip:
        check_strip()
        print("Lean strip data matches")
    print(replay(args.laps, args.bit))


if __name__ == "__main__":
    main()
