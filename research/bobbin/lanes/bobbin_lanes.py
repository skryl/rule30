"""Classify the stationary six-site controller and replay its physical operation column."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import (
    ANCHOR, NIBBLES, PERIOD, SPATIAL, START, tape,
)

NEXT = {"N": (3, 0, 4, 1, 4, 2, 1, 0), "C": (2, 0, 4, 1, 4, 3, 1, 0)}
SIX = ("001000", "001101", "110010", "110000", "110010", "001000", "110000", "001101")
OFFSET = (0, 2, 0, 1, 0, 0, 1, 2)


def _valid(program: str, initial: int) -> None:
    if not program or set(program)-set(NEXT) or initial not in range(8):
        raise ValueError("use a nonempty N/C instruction string and a state from zero to seven")


def date(program: str, initial: int = 0) -> int | None:
    """First zero turn with the supplied finite schedule followed by N forever."""
    _valid(program, initial)
    if initial == 4:
        return 0
    if initial == 2:
        return 1
    for k, op in enumerate(program):
        if (OFFSET[initial]+k) % 3 == 0:
            stop = "N" if initial == 5 and k == 0 else "C"
            if op == stop:
                return k+2
    return None


def states(program: str, initial: int = 0) -> tuple[int, ...]:
    _valid(program, initial)
    i, out = initial, [initial]
    for op in program:
        i = NEXT[op][i]
        out.append(i)
    return tuple(out)


def pole(k: int) -> int:
    if k < 0:
        raise ValueError("negative operation number")
    return -61787-PERIOD*k


def _west(program: str, backend: str) -> str:
    if backend == "auto" and not (EXE.is_file() and INVERSE_EXE.is_file()):
        raise RuntimeError("run make orbit_fast preload_fast for the physical replay")
    return tape(program, backend)


def initial_sites(program: str, backend: str = "auto") -> str:
    _valid(program, 0)
    west = _west(program, backend)
    return "".join(west[pole(k)] for k in range(len(program)))


def first_difference(p: str, q: str, backend: str = "auto") -> int:
    _valid(p, 0)
    _valid(q, 0)
    k = next((i for i, (a, b) in enumerate(zip(p, q)) if a != b), None)
    if k is None:
        raise ValueError("supply programs differing in their common interval")
    u = _west(p, backend)
    v = _west(q, backend)
    j = pole(k)
    assert u[j+1:] == v[j+1:] and u[j] != v[j]
    return j


@dataclass(frozen=True)
class Trial:
    six: tuple[str, ...]
    instructions: str
    initial: str
    alarms: tuple[int, ...]


def replay(program: str, initial: int = 0, backend: str = "auto") -> Trial:
    """Read a finite program prefix directly from one Rule 30 cone."""
    _valid(program, initial)
    west = _west(program, backend)
    row = Row(west+packet(initial), -len(west))
    points = []
    for k in range(len(program)):
        t = PERIOD*k
        points.extend(((t+ANCHOR, START, len(SPATIAL)), (t+64013, 2558, 6),
                       (t+64233, 2446, 2)))
    _, data = sample(row, points, backend)
    windows = tuple(data[1::3])
    raw = data[2::3]
    assert all(w[1] == "1" for w in raw)
    observed = "".join("C" if w[0] == "0" else "N" for w in raw)
    alarms = tuple(PERIOD*k+ANCHOR for k, w in enumerate(data[::3]) if w == SPATIAL)
    result = Trial(windows, observed, initial_sites(program, backend), alarms)
    expected = states(program, initial)[:-1]
    assert observed == program
    assert windows == tuple(SIX[i] for i in expected)
    assert alarms == tuple(PERIOD*k+ANCHOR for k, i in enumerate(expected) if i == 4)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program")
    parser.add_argument("--state", type=int, default=0)
    parser.add_argument("--compare")
    args = parser.parse_args()
    trial = replay(args.program, args.state)
    print("Initial packet", format(NIBBLES[args.state], "04b"))
    print("Initial western sites", trial.initial)
    print("Read operations", trial.instructions)
    print("Six cells", *trial.six)
    print("Sampled alarms", trial.alarms)
    print("First zero turn with N continuation", date(args.program, args.state))
    if args.compare:
        print("First differing west site", first_difference(args.program, args.compare))


if __name__ == "__main__":
    main()
