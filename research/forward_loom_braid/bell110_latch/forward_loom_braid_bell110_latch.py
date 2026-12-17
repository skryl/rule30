"""Replay a stationary six-bit receiver with a permanent disarm command."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import SEND, _block, preload, word
from research.forward_loom_braid.bell110_east.forward_loom_braid_bell110_east import (
    ARRIVAL, DATE, SENSOR, SIGN, START, WORD, _stock, hits,
)
from research.forward_loom_braid.bell110_link.forward_loom_braid_bell110_link import _receive
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.refrain.watch_head_canal_refrain import TAPS, seed

PERIOD, COMMAND, ROOT = 10080, 1666, 22
RING = 0x0110011001101110
SLEEP = 0xa8a8a8a8a8a8a8a8
EDITS = tuple((t, ROOT+t+j) for t, taps in ((170, TAPS[1:5]), (2878, TAPS[5:])) for j in taps)


def classify(bits):
    if len(binary(bits)) != 6:
        raise ValueError("expected six bits")
    flag = 1 << int(bits[::-1], 2)
    return "ring" if flag & RING else "sleep" if flag & SLEEP else "listen"


def data(a):
    """A common 22-bit spacer precedes the compact Refrain launch word."""
    return word(0x2040e, ROOT)+word(seed(a), 41)


def _lap(target, backend):
    y = _block(target, SEND, 26, 17, backend)
    y = _block(y, COMMAND, 14, 8, backend)
    if y[-2:] != "00":
        raise AssertionError("wrong command edge")
    rim, plate = _stock()
    z = _receive(preload(y[:-2], DATE, rim, backend)+plate, backend)
    if len(z) != PERIOD+len(target):
        raise AssertionError("wrong lap width")
    return z


@lru_cache(maxsize=4)
def tape(laps, backend="auto"):
    if laps < 1:
        raise ValueError("expected at least one lap")
    y = _lap("", backend)[-2300:]
    for _ in range(laps):
        y = _lap(y, backend)
    return y


def board(laps, east, backend="auto"):
    """Finite piece of the common infinite installation for the requested horizon."""
    y = tape(laps, backend)
    return Row(y+"000000001"+binary(east), -9-len(y))


@dataclass(frozen=True)
class Reading:
    backend: str
    first_flag: str
    second_flag: str
    windows: tuple[str, ...]
    gates: tuple[int, ...]
    actions: tuple[str, ...]
    first: int | None
    starts_checked: int


def replay(east, laps=3, *, edit=None, backend="auto"):
    """Check all alarm starts through the first hit or the requested horizon.

    An optional edit index 0..7 flips one generated source cell after observation.
    This is a separate intervention outside an autonomous run.
    """
    if edit is not None and (edit not in range(8) or east != data(1)):
        raise ValueError("use edit 0..7 on the positive run")
    x = board(laps, east, backend)
    stop = PERIOD*laps+START+len(WORD)
    qs = [(t, -890, 19) for t in range(stop)]
    qs.extend((t, ROOT+t, 41) for t in (170, 2878))
    for k in range(laps):
        t = PERIOD*k
        qs.extend([(t, -9, 9), (t+ARRIVAL, -8, 22), (t+ARRIVAL+8, 0, 8)])
    qs.append((laps*PERIOD, -9, 9))
    qs.sort()
    name, values = sample(x, qs, backend, flip=None if edit is None else EDITS[edit])
    obs = dict(zip(qs, values))

    def taps(t, indices):
        return "".join(obs[t, ROOT+t, 41][j] for j in indices)

    windows, gates, actions = [], [], []
    first = None
    awake = True
    for k in range(laps):
        t = k*PERIOD
        packet = obs[t+ARRIVAL, -8, 22]
        width = 9 if awake else 8
        arm = obs[t, -9, 9][:width]
        expected = word(256 if awake else 16, width)
        header = "01" if awake else word(87, 8)
        if arm != expected or not packet.startswith(word(COMMAND, 14)+header):
            raise AssertionError(("command", k, arm, packet))
        bits = packet[-6:]
        action = classify(bits) if awake else "asleep"
        gate = int(obs[t+ARRIVAL+8, 0, 8][::-1], 2)
        if gate != {"listen": 176, "ring": 48, "sleep": 0, "asleep": 128}[action]:
            raise AssertionError(("gate", k, action, gate))
        nxt = obs[t+PERIOD, -9, 9]
        if action == "ring":
            first = t+PERIOD+START
            if nxt != "0"*9:
                raise AssertionError(("missed reset", k, nxt))
        elif action == "listen":
            if nxt != word(256, 9):
                raise AssertionError(("lost listen", k, nxt))
        else:
            awake = False
            if nxt[:8] != word(16, 8):
                raise AssertionError(("lost sleep", k, nxt))
        windows.append(bits)
        gates.append(gate)
        actions.append(action)
        if first is not None:
            break

    end = first if first is not None else PERIOD*laps+START
    spatial = tuple(t for t in range(end+1) if obs[t, -890, 19] == SIGN)
    vertical = hits("".join(obs[t, -890, 19][SENSOR+890] for t in range(end+len(WORD))))
    expected = () if first is None else (first,)
    if spatial != expected or vertical != expected:
        raise AssertionError((spatial, vertical, expected))
    return Reading(name, taps(170, TAPS[1:5]), taps(2878, TAPS[5:]),
                   tuple(windows), tuple(gates), tuple(actions), first, end+1)


def check_data(backend="auto"):
    file = REPO_ROOT.joinpath("Rule30")/"ForwardLoomBraidBell110LatchData.lean"
    packed = dict(re.findall(r"def (\w+) : Nat := 0x([0-9a-f]+)", file.read_text()))
    q = [(9174, -2789, 1912), (10055, -1908, 1914)]
    q.extend((t, SENSOR, 1) for t in range(11085))
    q.sort()
    obs = dict(zip(q, sample(board(1, data(0), backend), q, backend)[1]))
    fields = {"crestRow": obs[9174, -2789, 1912], "returnRow": obs[10055, -1908, 1914],
              "track": "".join(obs[t, SENSOR, 1] for t in range(11085))}
    for key, bits in fields.items():
        if int(packed[key], 16) != int(bits[::-1], 2):
            raise AssertionError(("Lean replay", key))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", type=int, choices=(0, 1))
    parser.add_argument("--east", help="arbitrary raw bits at sites 0 and up")
    parser.add_argument("--laps", type=int, default=3)
    parser.add_argument("--edit", type=int, choices=range(8))
    parser.add_argument("--check-data", action="store_true")
    args = parser.parse_args()
    if (args.a is None) == (args.east is None):
        parser.error("choose one singleton or supply --east")
    if args.laps < 1:
        parser.error("need at least one lap")
    if args.check_data:
        check_data()
    print(replay(data(args.a) if args.east is None else args.east, args.laps, edit=args.edit))


if __name__ == "__main__":
    main()
