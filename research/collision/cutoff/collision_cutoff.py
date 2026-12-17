"""One stationary alarm for independently loaded Bobbin Lace words."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.collision.overview.collision import B, PULSE
from research.collision.dot.collision_dot import tile
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.weighted.weighted import OPS, TRIT, expand

GUARD = tile(0)
PACKETS = {op: expand(code) for op, (code, _, _) in OPS.items()}


def cycle():
    z = int(GUARD[::-1], 2)
    values = []
    for _ in range(12):
        values.append(z & 3)
        z ^= z >> 1 | z >> 2
    return tuple(values)


CLOCK = cycle()


def group(a, b):
    """The two operand choices affect separate, consecutive packet ranges."""
    if a not in ("0", "1") or b not in ("0", "1"):
        raise ValueError("expected two bits")
    return "A"+("A" if a == "1" else "B")+("NB" if b == "1" else "MN")+"PMNPMNM"


def program(u, v):
    return "".join(group(a, b) for a, b in zip(binary(u), binary(v), strict=True))


def due(base):
    if base < 0:
        raise ValueError("negative base time")
    return base+96*(base//20+2)


@lru_cache(maxsize=8)
def stripe(base, backend):
    """After the cutoff the last cell of the alternating target is high."""
    duration = due(base)+1
    length = 3*duration
    target = ("01"*length)[-length:]
    return preload(target, duration, CLOCK, backend)


def install(base, commands, backend="auto"):
    """Use the same stripe and guard words for every program of this base time."""
    blocks = "".join(PACKETS[c] for c in reversed(commands))
    panel = stripe(base, backend)+GUARD*(base//20+2)+blocks+PULSE
    return Row(panel, 13-4*(due(base)+1), "10", B)


def board(u, v, backend="auto"):
    return install(2340*len(u), program(u, v), backend)


def origin(n, index):
    return 132+8266*n-3586*index


@dataclass(frozen=True)
class Replay:
    engine: str
    slots: tuple
    arrivals: tuple
    hits: tuple
    width: int


def replay(u, v, backend="auto", *, tail=175):
    """Test the single fixed pattern at every tick and verify every pair transition."""
    row = board(u, v, backend)
    n = len(u)
    t = due(2340*n)
    if row.start != -759-54288*n or len(row.data) != 907+62554*n:
        raise AssertionError("panel geometry")
    slots, arrivals = [], []
    points = [(s, 12, 16) for s in range(t+tail+1)]
    wanted = {}
    time, loc = 0, origin(n, 0)
    for k, (a, b) in enumerate(zip(u, v, strict=True)):
        j = origin(n, k)
        slots.append((j-578, j-870))
        wanted[0, j-578], wanted[0, j-870] = a, b
        wanted[time, loc] = TRIT.states[1]
        wanted[time+432, loc-220] = TRIT.states[int(a)]
        delay = 12*int(a != b)
        wanted[time+852+delay, loc-452+delay] = TRIT.states[2 if delay else 0]
        time += 2340+5*delay
        loc += 5*delay-1246
        arrivals.append((time, loc))
    wanted[time, loc] = TRIT.states[1]
    wanted[t+1, 0] = "1010101010101"
    points.extend((s, i, len(value)) for (s, i), value in wanted.items())
    engine, values = sample(row, sorted(points), backend)
    hits = []
    for (s, i, w), value in zip(sorted(points), values, strict=True):
        if (s, i) in wanted and wanted[s, i] != value:
            raise AssertionError((s, i, value, wanted[s, i]))
        if i == 12 and w == 16 and value == PULSE:
            hits.append(s)
        if i == 12 and s > t and value[0] != "1":
            raise AssertionError("stripe failed")
    if hits != ([t] if u == v else []):
        raise AssertionError(("unexpected stationary alarm", hits))
    return Replay(engine, tuple(slots), tuple(arrivals), tuple(hits), len(row.data))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("u")
    cli.add_argument("v")
    args = cli.parse_args()
    print(replay(args.u, args.v))
