"""Two small fixed alarms on the retry circuit and its moving Queue bridge."""
from research import REPO_ROOT
from dataclasses import dataclass, field
from pathlib import Path
import re

from research.copper.dart.copper_dart import ranks
from research.cyclic.scan_twin.cyclic_scan_twin import validate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.moving_reel.bridge.moving_reel_bridge import carrier
from research.moving_reel.retry.moving_reel_retry import PERIOD, western
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row

HORIZONTAL = "01110101011111"
VERTICAL = "10100000101"
INDEX = -958
SENSOR = -948


@dataclass(frozen=True)
class Result:
    mode: str
    events: tuple
    column: str = field(repr=False)


def prepare(v, backend, turns, rank=None, delay=128):
    if v not in (0, 1) or turns < 1 or delay < 0:
        raise ValueError("invalid bit, duration or delay")
    if rank is None:
        tape = western(turns+1, backend)
        return Row(tape+"10"+str(v), 21-len(tape)), 0
    _, _, east = ranks(rank)
    m = 4*(delay+24)+100
    tape = carrier(m, turns, backend)
    target = tape+"10"+str(v)+east
    row = Row(preload(target, delay, (0,), backend), 21+6*m-len(tape)-delay)
    return row, delay+10*m


def replay(v, rank=None, delay=128, turns=4, backend="auto"):
    """Check both patterns at every ordinary candidate time."""
    row, extra = prepare(v, backend, turns, rank, delay)
    horizon = extra+PERIOD*turns
    windows = [(t, INDEX, len(HORIZONTAL)) for t in range(horizon+10)]
    name, raw = sample(row, windows, backend)
    column = "".join(s[SENSOR-INDEX] for s in raw)
    horizontal = tuple(t for t in range(horizon) if raw[t] == HORIZONTAL)
    vertical = tuple(t for t in range(horizon) if column.startswith(VERTICAL, t))
    expected = () if v else tuple(extra+1626+k*PERIOD for k in range(1, turns, 2))
    validate(horizontal, expected, "spatial alarm")
    validate(vertical, expected, "temporal alarm")
    return Result(name, horizontal, column)


def strips(backend="auto"):
    """Recompute all numerical witnesses in the Lean certificate."""
    tape = carrier(102, 3, backend)
    line = word(_evolve(int(tape[::-1], 2), 24), len(tape))[:-37]
    x = Row(line+"000", 620-len(line))
    p = 1037
    bands = {
        "incoming": (0, -3088, 3708),
        "origin": (p, -2051, 2051),
        "socket": (p+156, -1895, 1816),
        "rise": (p+172, -1879, 1794),
        "finish": (p+1103, SENSOR, 85),
        "crest": (p+11702, -3716, 2769),
        "panel": (p+12824, -2594, 2769),
        "landing": (p+13273, -2145, 2186),
        "stamp": (p+PERIOD+1103+482, INDEX, 21),
    }
    early = range(p+1113)
    seam = range(p+11692, p+PERIOD+1113)
    windows = list(bands.values())+[(t, SENSOR, 1) for span in (early, seam) for t in span]
    windows.sort()
    _, raw = sample(x, windows, backend)
    cells = dict(zip(windows, raw))
    ans = {k: cells[w] for k, w in bands.items()}
    ans["base"] = western(2, backend)[-2113:]
    ans["early"] = "".join(cells[t, SENSOR, 1] for t in early)
    ans["start"] = replay(1, turns=2, backend=backend).column[:1154]
    ans["seam"] = "".join(cells[t, SENSOR, 1] for t in seam)
    return {k: int(s[::-1], 2) for k, s in ans.items()}


def check(backend="auto"):
    text = REPO_ROOT.joinpath("Rule30").joinpath("MovingReelShortData.lean").read_text()
    witnesses = {k: int(value, 16) for k, value in re.findall(r"def (\w+) := (0x[0-9a-f]+)", text)}
    validate(witnesses, strips(backend), "launch and crossing records")


if __name__ == "__main__":
    check()
    for schedule in (None, 0, 1):
        for bit in (0, 1):
            print(schedule, bit, replay(bit, schedule))
