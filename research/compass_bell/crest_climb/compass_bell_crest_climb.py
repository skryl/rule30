"""A 14-phase marked cyclic tag alarm on every literal binary input."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_dial import compass_bell_crest_dial as dial
from research.compass_bell.crest_padded import compass_bell_crest_padded as padded
from research.compass_bell.crest_uniform.compass_bell_crest_uniform import source
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary

LETTERS = {"U": "1000000", "D": "0100000", "E": "00010000000000"}
WRITES = ("UU", "DDD", "", "E", "", "", "", "UUU", "DD", "", "", "", "", "")
MARK = 10


def feed(u):
    return "".join(LETTERS[x] for x in u)


P = Program(tuple(map(feed, WRITES)))


def seed(w):
    return feed("E"+"".join("U" if b == "1" else "D" for b in binary(w))+"E")


def amounts(u, p):
    parts = u.split("E")
    if len(parts) < 2:
        return []
    a, b = parts[0], parts[-1]
    joint = (5*a.count("U")+p+2*b.count("U"), 5*a.count("D")+2*b.count("D"))
    return [joint]+[(x.count("U"), x.count("D")) for x in parts[1:-1]]


def direct(phases):
    return [(0, 0)]+[(int(q == MARK), 0) for q in phases if q % 7 == 3]


def route(w, count=None):
    """Build every line from the input projection, keeping the operands separate."""
    roots = [i % 14 for i, x in enumerate(binary(w)) if x == "1"]
    u = "".join(WRITES[i] for i in roots)
    start = len(w) % 14
    depth = (15*len(w)+1).bit_length() if count is None else count
    yield direct(roots)
    if start % 7:
        hits = ((i+start) % 14 for i, b in enumerate(feed(u)) if b == "1")
        if depth:
            yield direct(hits)
        for _ in range(1, depth):
            yield [(0, 0)]
        return
    operands = amounts(u, start//7)
    for i in range(depth):
        yield [(0, 0)]+[(a >> i & 1, b >> i & 1) for a, b in operands]


def recover(window):
    """Invert the physical clock, then evaluate a padded frame as a passive readout."""
    saved = dial.recover(window)
    if saved is None:
        return None
    w, elapsed = saved
    for d, pairs in enumerate(route(w, elapsed)):
        if elapsed == 0:
            return d, padded.frame(P, w, d)
        elapsed -= len(pairs)
        if elapsed < 0:
            return None
    return None


@dataclass(frozen=True)
class Result:
    backend: str
    patch: int
    command: int | None
    generation: int | None
    first: int | None
    comparisons: int
    observed: tuple


def replay(w, depth=1, backend="auto"):
    if depth < 0:
        raise ValueError("negative depth")
    lines = list(route(w))
    stream = [pair for line in lines for pair in line]
    raw = dial.replay(stream, w, 0, backend)
    command, first = source(P, MARK, w, len(lines))
    if first is None:
        if raw.first is not None:
            raise AssertionError(("unexpected alarm", raw.first))
    else:
        low = sum(map(len, lines[:first]))
        if raw.first is None or not 400*low <= raw.first < 400*(low+len(lines[first])):
            raise AssertionError(("interval", first, raw.first))
    d = depth if first is None else min(depth, first)
    elapsed = sum(map(len, list(route(w, d))[:d]))
    r = dial.radius(len(w), elapsed)
    _, (window,) = sample(dial.board(stream, w), [(400*elapsed, -r, 2*r+1)], backend)
    actual = recover(window)
    if actual != (d, padded.frame(P, w, d)):
        raise AssertionError(("readout", d))
    q, slots = actual[1]
    return Result(raw.backend, raw.patch, command, first, raw.first, len(stream),
                  (d, q, len(slots.replace("-", ""))))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default=seed("11111100"))
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.tape, args.depth, args.backend))
