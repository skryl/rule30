"""Replay repeated physical Queue generation, return and one-cell interventions."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.mast.hidden_tile_mast import wall
from research.hidden_tile.pine.hidden_tile_pine import TONE, _clock
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.spruce.hidden_tile_spruce import CONTROL, TICKS, band, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PERIOD = 12958
STRIDE = 8688
STEP = PERIOD+STRIDE
LIFT = 8635
GUARD = 0x35A135C72029C7
CONTROLS = TONE*400 + f"{CONTROL:0{TICKS}b}"[::-1]


@lru_cache(maxsize=2)
def _packet(c):
    return packet(LIFT, int((str(int(c))+CONTROLS)[::-1], 2))


@lru_cache(maxsize=2)
def profile(s):
    """Known eastern field from one input, up to the last required guard bit."""
    z, w = s, 1
    for d in CONTROLS:
        w += z.bit_length() == w
        z = ((z << 2) ^ (z | (z << 1)) ^ int(d)) & ((1 << w)-1)
    if w < 4286:
        raise AssertionError("short incoming field")
    return f"{GUARD:054b}"[::-1]+f"{z % (1 << 4286):04286b}"[::-1]


def _stage(data, c):
    mouth = _inverse(data, 2, "11")+"1"
    low = _inverse(mouth, 4321, _clock())
    fixed = f"{wall(4321):04321b}"[::-1]+f"{GUARD:054b}"[::-1]
    clock, strip = _packet(c)
    return _inverse(low+fixed, LIFT, clock)+strip


@lru_cache(maxsize=5)
def _supply(rounds, c):
    """A suffix of the infinite installation sufficient for rounds renewals."""
    data = "00"
    for i in range(1, rounds+1):
        entry = _stage(data, c)
        if i > 1 and entry[-STEP*(i-1):] != data:
            raise AssertionError("inconsistent earlier prefix")
        data = entry[-STEP*i:]
    return data if rounds else ""


def prefix(rounds, c=0, s=1):
    if not isinstance(rounds, int) or rounds < 0 or c not in (0, 1) or s not in (0, 1):
        raise ValueError("expected nonnegative rounds and two binary inputs")
    return Row(_supply(rounds, c)+str(int(s)), -STEP*rounds)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    selectors: str
    tapes: str
    flips: tuple[tuple[int, int], ...]


def replay(rounds, c=0, s=1, backend="auto", veto=None):
    row = prefix(rounds, c, s)
    if veto is not None and (not 0 <= veto[0] < rounds or veto[1] not in ("writer", "child")):
        raise ValueError("expected a writer or child index in the replay")
    flips = ()
    states, tapes = str(int(s)), ""
    windows, expected = [(0, 0, 1)], [states]
    for i in range(rounds):
        h = -STRIDE*i-8689
        t = PERIOD*i+LIFT
        b = int(s ^ c)
        tapes += str(b)
        windows += [(t, h, 4340), (t, h+730, 12), (t, h+738, 1), (t+1, h+743, 1)]
        expected += [profile(b), band(5+2*b, 6), str(b), "1"]
        if veto is not None and veto[0] == i:
            if not b:
                raise ValueError("select an occupied writer and generated child")
            flips = ((t, h+738),) if veto[1] == "writer" else ((t+98, h+831),)
        if not b:
            windows += [(t+6, h+736, 12), (t+7, h+749, 1)]
            expected += [band(8, 6), "1"]
        if b and veto != (i, "writer"):
            windows.append((t+98, h+821, 19))
            expected.append(band(56, 9))
        windows.append((t+98, h+831, 1))
        expected.append(str(int(b and veto != (i, "writer"))))
        if b and veto != (i, "writer"):
            windows.append((t+99, h+841, 1))
            expected.append("1")
        s = int(b and (veto is None or veto[0] != i))
        states += str(s)
        windows.append((t+4323, h+1, 1))
        expected.append(str(s))
    if min(j-t for t, j, _ in windows) != row.start:
        raise AssertionError("incorrect west edge")
    name, values = sample(row, windows, backend, flips=flips)
    for w, want, observed in zip(windows, expected, values):
        if observed != want:
            k = next(k for k, (a, b) in enumerate(zip(want, observed)) if a != b)
            raise AssertionError(("incorrect physical bit", w, w[1]+k, want[k], observed[k]))
    return Result(name, len(row.data), states, tapes, flips)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("rounds", type=int, nargs="?", default=4)
    p.add_argument("--control", type=int, dest="c", default=0)
    p.add_argument("--selector", type=int, dest="s", default=1)
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", nargs=2, metavar=("INDEX", "CONTACT"))
    args = p.parse_args()
    if args.veto:
        args.veto = (int(args.veto[0]), args.veto[1])
    print(replay(**vars(args)))
