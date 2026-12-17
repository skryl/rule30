"""A recurring physical contact and the growing five-rule FIFO.

The command never changes. The controller emits X, P and Z, then
restarts. Changing the single input contact to one selects H and
a stationary alarm. An optional delayed diagnostic is separate.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_four_station.hidden_tile_holly_four_station import (
    ADMIT, ANCHOR, PERIOD, PIN, SPATIAL, START, preload, tape,
)

P, Y, X, Z, H = "10000", "00100", "01000", "00110", "01001"
RULES = (P, Y, X, "0", Z)
SITES = (2438, 2427, 2424, 2423, 2437)
EDGE = 64021


def sweep(tape: str, phase: int = 4) -> tuple[str, int]:
    if phase not in range(5) or set(tape) - set("01"):
        raise ValueError("expected a binary tape and phase in range(5)")
    word = "".join(RULES[(phase+i) % 5] for i, b in enumerate(tape) if b == "1")
    return word, (phase+len(tape)) % 5


def flush(r: int) -> tuple[str, ...]:
    """Check the entire terminating run, one raw command at a time."""
    if r < 0:
        raise ValueError("negative population")
    phases = (4, 4, 0, 0, 1, 1)
    stages = (Y*r+H, Y*r+P+"0", Y*r+Z, X*(r+1)+"0", Y*(r+1), "0"*(r+1))
    word = "0000"+stages[0]
    t = 0
    for phase, stage in zip(phases, stages):
        if t == 0:
            word, t = word[4:], 4
        assert t % 5 == phase and word == stage
        for _ in stage:
            assert word
            word = word[1:] + (RULES[t % 5] if word[0] == "1" else "")
            t += 1
    assert not word and t == 4+26*(r+1)+2
    return stages+("",)


@dataclass(frozen=True)
class Read:
    active: str
    tickets: tuple[str, ...]
    fifo: str


def decode(suffix: str, *, backend: str = "auto") -> Read:
    """Read one row from site 2423 through its last eastern one.

    Each slot needs only its own current suffix. A fixed inverse map
    undoes the moving-frame mixing. No preceding samples are arguments.
    """
    if not suffix or set(suffix) - set("01") or suffix[-1] != "1":
        raise ValueError("expected a binary suffix through the rightmost one")
    edge = 2423+len(suffix)-1
    k, rem = divmod(edge-EDGE-301, PERIOD)
    if k < 0 or rem:
        raise ValueError("unrecognized edge at a sweep observation")
    active = "".join(suffix[i-2423] for i in SITES)
    tickets = []
    for i in range(k):
        lag = PERIOD*(k-i)-4
        slot = suffix[2426+lag-2423:]
        tickets.append(preload(slot, lag, (0,), backend)[:5])
    return Read(active, tuple(tickets), "".join(t for t in tickets if t == Y)+active)


@dataclass(frozen=True)
class Trial:
    glyphs: tuple[str, ...]
    prints: tuple[str, ...]
    alarms: tuple[int, ...]
    last: Read


def replay(rounds: int = 4, *, stop: int | None = None, backend: str = "auto") -> Trial:
    """Check a finite cone from the prepared area preceding contact.

    A stop at turn zero selects the other initial row at the contact.
    A later stop flips the contact on the separately specified turn.
    """
    if rounds < 1 or stop is not None and (not 0 <= stop < rounds or stop % 3):
        raise ValueError("use positive rounds and a stop at a multiple of three within the run")
    if backend == "auto" and not (EXE.is_file() and INVERSE_EXE.is_file()):
        raise RuntimeError("run make orbit_fast preload_fast for the full replay")
    west = tape("N"*(rounds+1), backend)
    row = Row(west+packet(0), -len(west))
    edit = None if stop is None else (stop*PERIOD+ADMIT, PIN)
    observe = rounds-1 if stop is None else stop
    points = []
    for k in range(rounds):
        t = k*PERIOD+ADMIT
        points += [(k*PERIOD+ANCHOR, START, len(SPATIAL)), (t+301, 2423, 16), (t+305, 2426, 5)]
        if k == observe:
            points.append((t+301, 2423, EDGE+k*PERIOD+301-2423+2))
    points.sort()
    _, data = sample(row, points, backend, flip=edit)
    windows = dict(zip(points, data))
    active, prints, alarms = [], [], []
    for k in range(rounds):
        t = k*PERIOD+ADMIT
        signal = windows[(t+301, 2423, 16)]
        active.append("".join(signal[i-2423] for i in SITES))
        prints.append(windows[(t+305, 2426, 5)])
        if windows[(k*PERIOD+ANCHOR, START, len(SPATIAL))] == SPATIAL:
            alarms.append(k*PERIOD+ANCHOR-ADMIT)
        if k == observe:
            suffix = windows[(t+301, 2423, EDGE+k*PERIOD+301-2423+2)]
            assert suffix[-2:] == "10"
            last = decode(suffix[:-1], backend=backend)
    live = rounds if stop is None else stop
    assert active[:live] == [(X, P, Z)[i % 3] for i in range(live)]
    assert [p == Y for p in prints[:live]] == [i % 3 == 2 for i in range(live)]
    assert last.tickets == tuple(prints[:observe])
    w = X
    for _ in range(observe):
        w, phase = sweep(w)
        assert phase == 4
    if stop is not None:
        assert active[stop:] == ([H, P]+["00000"]*rounds)[:rounds-stop]
        w = w[:-1]+"1"
        assert w == flush(stop//3)[0]
    assert last.fifo == w
    expected = [] if stop is None else [k*PERIOD+ANCHOR-ADMIT for k in range(stop+2, rounds)]
    assert alarms == expected
    return Trial(tuple(active), tuple(prints), tuple(alarms), last)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--stop", type=int, help="turn 0 selects H initially, later multiples of 3 are diagnostic")
    args = parser.parse_args()
    result = replay(args.rounds, stop=args.stop)
    print("Active words", *result.glyphs)
    print("Five adjacent sites", *result.prints)
    print("Decoded sweep", result.last.fifo)
    print("Sampled alarms", result.alarms)


if __name__ == "__main__":
    main()
