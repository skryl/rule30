"""A matched prefix steers recurrent short and long Rule 30 routes."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_delay_rate as rate
from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow import hidden_tile_follow_unary as unary
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge_proof import layers


@cache
def controller():
    """Outward from -2521, a common western tail for all inputs."""
    parts = []
    p = 48
    for _ in range(17):
        for op in (None, None, None, "N", None, "H"):
            if op is None:
                parts.append(f"{phase.layers(1)[p%34]:01194b}")
                p += 13
            else:
                parts.append(f"{unary.fields(op)[p%34]:03789b}")
                p += 19
    return "".join(parts)


def install(f, g, w):
    """Encode each triple independently, without finding a match or computing parity."""
    if len(binary(f)) != len(binary(g)) or len(g) != len(binary(w)):
        raise ValueError("one request, enable and payload per slot")
    warmup = "".join(f"{phase.layers(1)[p]:01194b}"[::-1] for p in (1, 22))
    converter = f"{layers()[17]:0764b}"[::-1]
    bank = "".join(rate.slot(int(a), int(b), 1-int(c))+rate.slot(0, 0, 1-int(c))*90
                   for a, b, c in zip(f, g, w, strict=True))
    return Row(warmup+converter+bank, -2520, controller(), rate.slot(0, 0, 1))


@dataclass(frozen=True)
class Leg:
    tick: int
    site: int
    report: str
    early: str
    late: str
    return_bit: str


@dataclass(frozen=True)
class Report:
    engine: str
    through: int
    legs: tuple[Leg, ...]


def replay(f, g, w, *, count=2, backend="auto", flip=False):
    """Scan the stationary marker then sample both candidate legs without steering."""
    if count < 1:
        raise ValueError("positive number of legs required")
    x = install(f, g, w)
    through = 3020+12354*32*max(0, len(f)-1)
    events = []
    for word in MARKS:
        engine, t = first(x, word, through, backend, site=-175)
        if t is not None:
            events.append(t)
    if not events:
        return Report(engine, through, ())
    start = min(events)
    windows = []
    for n in range(count):
        t, i = start+9260*n, -175-3094*n
        windows.extend(((t, i, 17), (t+871, i-323, 17), (t+905, i-289, 17), (t+1776, i-612, 1)))
    _, readings = sample(x, windows, engine, flip=(start, -175) if flip else None)
    return Report(engine, through, tuple(Leg(*windows[i][:2], *readings[i:i+4])
                                         for i in range(0, len(readings), 4)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("f", help="requests, first slot first")
    parser.add_argument("g", help="enables")
    parser.add_argument("w", help="payload bits")
    parser.add_argument("--count", type=int, default=2)
    parser.add_argument("--flip", action="store_true", help="diagnostic edit after the first report")
    args = parser.parse_args()
    print(replay(args.f, args.g, args.w, count=args.count, flip=args.flip))
