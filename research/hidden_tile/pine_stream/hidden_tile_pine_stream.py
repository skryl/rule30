"""Replay finite prefixes of an unbounded Pine register on a full causal cone."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.mast.hidden_tile_mast import seed, wall
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.pine.hidden_tile_pine import LIFT, STRIDE, PERIOD, _clock, _stage, profile
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

STEP = PERIOD+STRIDE


@lru_cache(maxsize=5)
def _supply(rounds, c):
    """Keep the determined interval, padding to even width for the next inverse."""
    data = "00"
    for i in range(1, rounds+1):
        w = STEP*i
        entry = _stage(data, c, 1)
        if i > 1 and entry[-STEP*(i-1):] != data[-STEP*(i-1):]:
            raise AssertionError("inconsistent earlier prefix")
        data = entry[-w-w%2:]
    return data[-STEP*rounds:] if rounds else ""


def prefix(rounds, c, s):
    if not isinstance(rounds, int) or rounds < 0 or c not in (0, 1) or s not in (0, 1):
        raise ValueError("expected nonnegative rounds and two binary controls")
    return Row(_supply(rounds, c)+str(int(s)), -STEP*rounds)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    states: str
    flips: tuple[tuple[int, int], ...]


def replay(rounds, c=0, s=1, backend="auto", veto=None):
    row = prefix(rounds, c, s)
    if veto is not None and (not 0 <= veto[0] < rounds or veto[1] not in ("writer", "child")):
        raise ValueError("expected a writer or child index in the replay")
    flips = ()
    windows, expected = [(0, 0, 1)], [str(s)]
    states = str(s)
    for i in range(rounds):
        j = -STRIDE*i
        h = j-7157
        t = PERIOD*i+LIFT
        windows += [(t, h, 4340), (t+6, h+72, 1)]
        expected += [f"{seed(False, False, True):01665b}"[::-1]+profile(s ^ c), "1"]
        if veto != (i, "writer"):
            windows.append((t+790, h+849, 1))
            expected.append("0")
        s ^= c
        if veto is not None and veto[0] == i:
            flips = ((t+6, h+72),) if veto[1] == "writer" else ((t+790, h+849),)
            s = 0
        states += str(s)
        windows.append((t+4323, h+1, 1))
        expected.append(str(s))
    if min(i-t for t, i, _ in windows) != row.start:
        raise AssertionError("incorrect western end of the light cone")
    name, observed = sample(row, windows, backend, flips=flips)
    for window, q, p in zip(windows, expected, observed):
        if p != q:
            raise AssertionError(("unexpected physical profile", window))
    return Result(name, len(row.data), states, flips)


@lru_cache(maxsize=2)
def _boot_supply(rounds):
    data = _supply(rounds, 0)
    if len(data) % 2 == 0:
        data = "0"+data
    return _inverse(_inverse(data, 2, "11")+"1", 4321, _clock())


def boot(rounds, b=1, s=1):
    """Start with a fresh tape 0b followed by rounds further occupied jobs."""
    if not isinstance(rounds, int) or rounds < 0 or b not in (0, 1) or s not in (0, 1):
        raise ValueError("expected nonnegative rounds and two binary inputs")
    low = _boot_supply(rounds)
    high = f"{wall(4321):04321b}"[::-1]+f"{seed(False, False, b):01665b}"[::-1]+profile(s)
    return Row(low+high, -4321-len(low))


def memory(rounds, b=1, s=1, backend="auto", veto=None):
    row = boot(rounds, b, s)
    if veto is not None and (not b or veto not in ("writer", "child")):
        raise ValueError("expected an occupied initial writer or child")
    flips = ()
    windows = [(0, 66, 1), (6, 72, 1)]
    expected = [str(int(b))]*2
    if b and veto != "writer":
        windows.append((790, 849, 1))
        expected.append("0")
    if veto:
        flips = ((6, 72),) if veto == "writer" else ((790, 849),)
    bit = int(s and b and not veto)
    for i in range(rounds+1):
        t, j = 4323+PERIOD*i, 1-STRIDE*i
        windows.append((t, j, 1))
        expected.append(str(bit))
        if i < rounds:
            h, z = j-7157, t+LIFT
            windows += [(z, h, 4340), (z+6, h+72, 1), (z+790, h+849, 1)]
            expected += [f"{seed(False, False, True):01665b}"[::-1]+profile(bit), "1", "0"]
    name, observed = sample(row, windows, backend, flips=flips)
    for window, q, p in zip(windows, expected, observed):
        if p != q:
            raise AssertionError(("unexpected memory profile", window))
    return Result(name, len(row.data), str(bit)*(rounds+1), flips)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("rounds", type=int, nargs="?", default=8)
    p.add_argument("--control", type=int, dest="c", default=0)
    p.add_argument("--selector", type=int, dest="s", default=1)
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", nargs=2, metavar=("INDEX", "CONTACT"))
    args = p.parse_args()
    if args.veto:
        args.veto = (int(args.veto[0]), args.veto[1])
    print(replay(**vars(args)))
