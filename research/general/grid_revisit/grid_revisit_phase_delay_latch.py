"""Two independent literal pins per slot. A queried data bit controls repeated pulse timing."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_pair as pair
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge_proof import layers
from research.hidden_tile.overview.hidden_tile import WORDS


@cache
def west():
    return "".join(f"{phase.layers(1)[(24+13*k)%34]:01194b}" for k in range(34))


@cache
def slot():
    pad = WORDS[0]*6
    q = int((pad+pair.slot(0, 0)+pad+WORDS[0])[::-1], 2)
    for _ in range(2):
        q = phase.tick(q)
    return f"{q%(1<<702):0702b}"[::-1]


def data(k):
    return 1101+702*k


def query(k):
    return 1106+702*k


def install(f, w):
    if len(binary(f)) != len(binary(w)):
        raise ValueError("one stored bit per request required")
    converter = f"{layers()[19]:0764b}"[::-1]
    body = list(converter+slot()*len(f))
    for k, (request, bit) in enumerate(zip(f, w, strict=True)):
        body[query(k)] = request
        body[data(k)] = bit
    return Row("".join(body), 0, west(), slot())


# These two patterns, read left to right, correspond to the two stored values.
ANSWERS = ("10001100010001100", MARKS[0])


@dataclass(frozen=True)
class Visit:
    tick: int
    site: int
    cell: str
    word: str


@dataclass(frozen=True)
class Report:
    engine: str
    through: int
    visits: tuple[Visit, ...]


def replay(f, w, *, count=3, backend="auto", flip=None):
    """Locate the first answer without consulting the request or data bits.

    For visit n the cell is sampled at the indicated tick and site. The
    word is sampled 34 ticks later starting 18 cells farther east. An
    optional flip toggles the cell just after sampling on one visit. This
    separate diagnostic disrupts that visit's word.
    """
    if count < 1:
        raise ValueError("positive number of visits required")
    if flip is not None and not 0 <= flip < count-1:
        raise ValueError("a flip requires a following visit")
    x = install(f, w)
    through = 4059+2388*max(0, len(f)-1)
    hits = []
    for word in ANSWERS:
        engine, t = first(x, word, through, backend, site=-198)
        if t is not None:
            hits.append(t)
    if not hits:
        return Report(engine, through, ())
    start = min(hits)-34
    windows = []
    for n in range(count):
        t, i = start+1776*n, -216-612*n
        windows.extend(((t, i, 1), (t+34, i+18, 17)))
    change = None if flip is None else windows[2*flip][:2]
    _, readings = sample(x, windows, engine, flip=change)
    visits = tuple(Visit(*windows[i][:2], *readings[i:i+2]) for i in range(0, len(readings), 2))
    return Report(engine, through, visits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("requests", help="query bits, first slot first")
    parser.add_argument("data", help="literal stored bits")
    parser.add_argument("--count", type=int, default=3)
    parser.add_argument("--flip", type=int, help="toggle the generated cell after visit n (zero-based)")
    args = parser.parse_args()
    print(replay(args.requests, args.data, count=args.count, flip=args.flip))
