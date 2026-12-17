"""Exact cones of an indefinitely rearmed stationary Queue oscillator."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.cedar.hidden_tile_cedar import _stage, profile
from research.hidden_tile.spruce.hidden_tile_spruce import band
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import Command, compile_program
from research.watch_head.fork.watch_head_fork import undo

PERIOD = 153004
STATION = -8713
GAPS = (13004, 13006, 13008)


def _put(data, c, backend):
    return (undo(1, data, str(c), backend) if data else "") + str(c)+"0"


@lru_cache(maxsize=8)
def supply(count, hold=False, backend="auto"):
    """Each pass preserves the known prefix below the selector."""
    if not count:
        return ""
    data = supply(count-1, hold, backend)
    for _ in range(7):
        data = _put(data, 0, backend)
    data = compile_program([Command(1, 598, 0 if hold else 1)], data, backend)
    data = _put(_put(data, 0, backend), 1, backend)
    data = _stage(data, 0)[3*12958:]
    if len(data) != PERIOD*count:
        raise AssertionError("incorrect western span")
    if count > 1 and data[PERIOD:] != supply(count-1, hold, backend):
        raise AssertionError("inconsistent western prefix")
    return data


def prefix(turns, selector=0, hold=False, backend="auto"):
    if not isinstance(turns, int) or turns < 1 or selector not in (0, 1):
        raise ValueError("expected positive turns and binary selector")
    # Include the entire past of the station through the final sample.
    data = supply(turns+1, hold, backend)[PERIOD+STATION:]
    return Row(data+str(int(selector))+"1", -len(data))


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    tapes: str
    turns: int
    flips: tuple[tuple[int, int], ...]
    first_break: int | None
    differences: tuple[int, ...]


def replay(turns=2, selector=0, hold=False, backend="auto", wake=None, veto=None):
    row = prefix(turns, selector, hold, backend)
    if wake is not None and (selector or not 0 <= wake < turns):
        raise ValueError("wake requires an initially silent run and an in-range index")
    if veto is not None and (not 0 <= veto[0] < turns or veto[1] not in ("writer", "child")):
        raise ValueError("expected a writer or child index in the replay")
    s = int(selector)
    windows, expected, flips = [], [], []
    tapes = ""
    cold = []
    for i in range(turns):
        d = PERIOD*i
        windows.append((d, 0, 2))
        expected.append(str(s)+"1")
        if wake == i:
            flips.append((d, 0))
            s = 1
        tapes += str(s)
        t, h = d+8635, -8689
        windows += [(t, h, 4340), (t, h+730, 12), (t, h+738, 1), (t+1, h+743, 1)]
        expected += [profile(s), band(5+2*s, 6), str(s), "1"]
        if veto is not None and veto[0] == i:
            if not s:
                raise ValueError("select an occupied writer and generated child")
            flips.append((t, h+738) if veto[1] == "writer" else (t+98, h+831))
        if not s:
            windows += [(t+6, h+736, 12), (t+7, h+749, 1)]
            expected += [band(8, 6), "1"]
        if s and veto != (i, "writer"):
            windows.append((t+98, h+821, 19))
            expected.append(band(56, 9))
        windows.append((t+98, h+831, 1))
        expected.append(str(int(s and veto != (i, "writer"))))
        s = int(s and (veto is None or veto[0] != i))
        cold.append(not s)
        windows += [(d+12958, -8688, 1), (d+12960, -8690, 2)]
        expected += [str(s), str(1-s)+"1"]
        s = int(hold and s)
    end = PERIOD*turns
    windows.append((end, 0, 2))
    expected.append(str(s)+"1")
    name, values = sample(row, windows, backend, flips=flips)
    for w, want, observed in zip(windows, expected, values):
        if observed != want:
            u = next(m for m, (a, b) in enumerate(zip(want, observed)) if a != b)
            raise AssertionError(("incorrect physical bit", w, w[1]+u, want[u], observed[u]))
    _, column = sample(row, ((t, STATION, 1) for t in range(end)), name, flips=flips)
    differences = tuple(t for t in range(PERIOD, end) if column[t] != column[t-PERIOD])
    want = tuple(i*PERIOD+t for i in range(1, turns) if cold[i] != cold[i-1] for t in GAPS)
    if differences != want:
        raise AssertionError(("incorrect oscillator", differences[:10], want))
    for i, b in enumerate(cold):
        if any(column[i*PERIOD+t] != str(int(b)) for t in GAPS):
            raise AssertionError(("incorrect launch", i, b))
    return Result(name, len(row.data), tapes, turns, tuple(flips),
                  differences[0] if differences else None, differences)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("turns", type=int, nargs="?", default=2)
    p.add_argument("--selector", type=int, default=0)
    p.add_argument("--hold", action="store_true")
    p.add_argument("--wake", type=int)
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", nargs=2, metavar=("INDEX", "CONTACT"))
    args = p.parse_args()
    if args.veto:
        args.veto = (int(args.veto[0]), args.veto[1])
    print(replay(**vars(args)))
