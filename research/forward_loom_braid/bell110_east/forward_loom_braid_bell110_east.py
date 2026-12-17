"""A stationary Rule 30 alarm with a new eastern input each return."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_clock import SENSOR, START, WORD, hits
from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import (
    LAUNCH, OUTWARD, PATCH, RECEIVE, SEND, _block, load, preload, stock, word,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

PERIOD, ARRIVAL = 10079, 10055
DIST, DATE = 8226, 9050
COMMAND = 1855
SIGN = word(380385, 19)


@lru_cache(maxsize=4)
def _stock():
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    plate = "".join(str(stock(73+j)) for j in range(-DIST-2, -29))
    return rim, plate


def _lap(target, backend):
    """Prepare an entire lap backwards, without access to the eastern data."""
    y = _block(target, SEND, 26, 17, backend)
    y = _block(y, COMMAND, 13, 7, backend)
    if y[-2:] != "00":
        raise AssertionError("wrong command edge")
    rim, plate = _stock()
    y = preload(y[:-2], DATE, rim, backend)
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(LAUNCH, y+"0"*1280, backend)
    y = _block(y, OUTWARD, 28, 18, backend)
    y = _block(y, RECEIVE, 31, 22, backend)
    if len(y) != PERIOD+len(target):
        raise AssertionError("wrong lap width")
    return y


@lru_cache(maxsize=8)
def tape(laps, backend="auto"):
    if laps < 1:
        raise ValueError("need at least one lap")
    # Cover the whole backward cone of the 13-tick detector following the final contact.
    y = _lap("", backend)[-2300:]
    for _ in range(laps):
        y = _lap(y, backend)
    return y


def board(laps, *, east="", right="0", backend="auto"):
    """Return the finite piece needed for exactly this horizon."""
    y = tape(laps, backend)
    return Row(y+"000000001"+binary(east), -9-len(y), right=right)


def mux(abc):
    a, b, c = binary(abc)
    return int(a if b == "1" else c)


@dataclass(frozen=True)
class Run:
    backend: str
    inputs: tuple[str, ...]
    gates: tuple[int, ...]
    first: int | None
    starts_checked: int


def replay(laps=3, *, east="", right="0", flip=None, backend="auto"):
    """Check every alarm start through the first alarm or requested absence horizon.

    Optional flip=(zero-based lap, site 8/9/10) toggles one arrival cell before
    its local update. This is a separate causal test, outside autonomous operation.
    """
    row = board(laps, east=east, right=right, backend=backend)
    changes = []
    if flip is not None:
        lap, site = flip
        if lap not in range(laps) or site not in (8, 9, 10):
            raise ValueError("expected (lap, physical site 8, 9 or 10)")
        changes.append((lap*PERIOD+ARRIVAL, site))
    stop = PERIOD*laps+START+len(WORD)
    checks = [(i, -890, 19) for i in range(stop)]
    for k in range(laps):
        t = k*PERIOD
        checks.extend([(t, -9, 9), (t+ARRIVAL, -7, 18), (t+ARRIVAL+7, 0, 8)])
    checks.append((laps*PERIOD, -9, 9))
    checks.sort()
    name, raw = sample(row, checks, backend, flips=changes)
    obs = dict(zip(checks, raw))
    inputs, gates = [], []
    first = None
    for k in range(laps):
        t = k*PERIOD
        packet = obs[t+ARRIVAL, -7, 18]
        if obs[t, -9, 9] != "000000001" or packet[:15] != word(COMMAND, 13)+"01":
            raise AssertionError(("command", k, packet))
        abc = list(packet[-3:])
        if flip is not None and flip[0] == k:
            j = flip[1]-8
            abc[j] = str(1-int(abc[j]))
        inputs.append("".join(abc))
        fire = mux(inputs[-1])
        byte = int(obs[t+ARRIVAL+7, 0, 8][::-1], 2)
        gates.append(byte)
        if byte != 176-128*fire or obs[t+PERIOD, -9, 9] != "0"*8+str(1-fire):
            raise AssertionError(("gate", k, byte))
        if fire:
            first = t+PERIOD+START
            break
    if flip is not None and flip[0] >= len(inputs):
        raise ValueError("requested intervention is after the receiver has fired")
    end = first if first is not None else PERIOD*laps+START
    trace = "".join(obs[t, -890, 19][SENSOR+890] for t in range(end+len(WORD)))
    spatial = tuple(t for t in range(end+1) if obs[t, -890, 19] == SIGN)
    expected = () if first is None else (first,)
    if spatial != expected or hits(trace) != expected:
        raise AssertionError((spatial, hits(trace), expected))
    return Run(name, tuple(inputs), tuple(gates), first, end+1)


def check_strip(backend="auto"):
    """Recover every packed Lean witness from the same raw configuration."""
    row = board(1, backend=backend)
    windows = {"beginRow": (0, -1883, 1874), "crestRow": (9174, -2788, 1911),
               "returnRow": (10055, -1907, 1913)}
    checks = sorted([*windows.values(), *((t, SENSOR, 1) for t in range(11084))])
    _, raw = sample(row, checks, backend)
    obs = dict(zip(checks, raw))
    data = {key: obs[w] for key, w in windows.items()}
    data["track"] = "".join(obs[t, SENSOR, 1] for t in range(11084))
    file = REPO_ROOT.joinpath("Rule30")/"ForwardLoomBraidBell110EastData.lean"
    packed = dict(re.findall(r"def (\w+) : Nat := 0x([a-f0-9]+)", file.read_text()))
    if packed != {key: f"{int(s[::-1], 2):x}" for key, s in data.items()}:
        raise AssertionError("Lean strip mismatch")


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("--laps", type=int, default=3)
    args.add_argument("--east", default="")
    args.add_argument("--right", default="0")
    args.add_argument("--flip", type=int, nargs=2, metavar=("LAP", "SITE"))
    args.add_argument("--check-strip", action="store_true")
    cli = args.parse_args()
    if cli.check_strip:
        check_strip()
    print(replay(cli.laps, east=cli.east, right=cli.right, flip=cli.flip))


if __name__ == "__main__":
    main()
