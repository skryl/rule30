"""Compare a finite stationary receiver with repeated waiting on the same east."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.forward_loom_braid.bell110_east.forward_loom_braid_bell110_east import (
    ARRIVAL, COMMAND, PERIOD, SENSOR, SIGN, START, WORD, board as repeated,
    hits, mux, stock, word,
)
from research.forward_loom_braid.bell110_link.forward_loom_braid_bell110_link import ROOT, TERMINAL, _lap, _receive
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.refrain.watch_head_canal_refrain import seed


def data(a):
    """Only site 45 differs."""
    if a not in (0, 1):
        raise ValueError("expected singleton 0 or 1")
    return "0"*ROOT+word(seed(a), 41)


@lru_cache(maxsize=8)
def controls(samples, backend="auto"):
    if samples < 1:
        raise ValueError("need at least one sample")
    plate = "".join(str(stock(73+i)) for i in range(-2300, -29))
    y = _lap(_receive(plate, backend), TERMINAL, backend)
    for _ in range(samples-1):
        y = _lap(y, COMMAND, backend)
    return y


def board(samples, east, backend="auto"):
    """The finite support for all observations through the final alarm window."""
    y = controls(samples, backend)
    return Row(y+"000000001"+binary(east), -9-len(y))


@dataclass(frozen=True)
class Reading:
    backend: str
    samples: int
    seen: tuple[str, ...]
    gates: tuple[int, ...]
    first: int | None
    starts_checked: int


def replay(samples, east, backend="auto"):
    """Check each five-site sample and the first spatial and vertical alarms."""
    x = board(samples, east, backend)
    stop = PERIOD*samples+START+len(WORD)
    qs = [(t, -890, 19) for t in range(stop)]
    apertures = [(k*PERIOD+ARRIVAL, 8, 5) for k in range(samples)]
    for k in range(samples):
        t = k*PERIOD
        qs.extend([(t, -9, 9), (t+ARRIVAL, -7, 20), (t+ARRIVAL+7, 0, 8)])
    qs.append((PERIOD*samples, -9, 9))
    qs.sort()
    name, values = sample(x, qs, backend)
    obs = dict(zip(qs, values))
    other = repeated(samples, east=east, backend=backend)
    check = sample(other, apertures, backend)[1]
    for t, w in enumerate(check):
        if obs[t*PERIOD+ARRIVAL, -7, 20][-5:] != w:
            raise AssertionError(("aperture disagrees", t, w))

    gates = []
    first = None
    for k, w in enumerate(check):
        t = k*PERIOD
        final = k == samples-1
        cmd = TERMINAL if final else COMMAND
        face = obs[t+ARRIVAL, -7, 20]
        if obs[t, -9, 9] != "000000001" or face[:15] != word(cmd, 13)+"01":
            raise AssertionError(("command", k, face))
        fire = mux(w[:3])
        gate = int(obs[t+ARRIVAL+7, 0, 8][::-1], 2)
        gates.append(gate)
        expected = (255 if fire else 95) if final else 176-128*fire
        reset = "000000000" if fire else ("000011011" if final else "000000001")
        if gate != expected or obs[t+PERIOD, -9, 9] != reset:
            raise AssertionError(("gate", k, gate))
        if fire:
            first = t+PERIOD+START
            break

    end = first if first is not None else PERIOD*samples+START
    spatial = tuple(t for t in range(end+1) if obs[t, -890, 19] == SIGN)
    vertical = hits("".join(obs[t, -890, 19][SENSOR+890] for t in range(end+len(WORD))))
    predicted = () if first is None else (first,)
    if spatial != predicted or vertical != predicted:
        raise AssertionError((spatial, vertical, predicted))
    return Reading(name, samples, tuple(check[:len(gates)]), tuple(gates), first, end+1)


def check_data(backend="auto"):
    """Check both full post-return words in the third-sample Lean proof."""
    file = REPO_ROOT.joinpath("Rule30")/"ForwardLoomBraidBell110LadderThird.lean"
    packed = dict(re.findall(r"def (a[12]) : Nat := 0x([0-9a-f]+)", file.read_text()))
    qs = [(PERIOD*k, 0, PERIOD*k+70) for k in (1, 2)]
    actual = sample(board(3, data(0), backend), qs, backend)[1]
    for k, v in enumerate(actual, 1):
        if int(v[::-1], 2) != int(packed[f"a{k}"], 16):
            raise AssertionError(("post-return data", k))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", type=int, choices=(0, 1))
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--east", help="literal eastern half-line followed by zeros")
    parser.add_argument("--check-data", action="store_true")
    args = parser.parse_args()
    if (args.a is None) == (args.east is None):
        parser.error("choose one singleton input or supply --east")
    if args.samples < 1:
        parser.error("need at least one sample")
    if args.check_data:
        check_data()
    print(replay(args.samples, data(args.a) if args.east is None else args.east))


if __name__ == "__main__":
    main()
