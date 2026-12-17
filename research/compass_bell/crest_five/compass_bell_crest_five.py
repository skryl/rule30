"""Two 13-tick permutations on a live five-cell Rule 30 register."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell.crest_pivot.compass_bell_crest_pivot import MARKER
from research.compass_bell.crest_pivot_port.compass_bell_crest_pivot_port import dock
from research.hidden_tile.overview.hidden_tile import WORDS
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


WORDS5 = (6, 22, 12, 19, 11)
PACKETS = (80091, 80694)
PINS = (0x339833, 0xe6636)
MOVES = ((1, 2, 3, 4, 0), (2, 0, 3, 4, 1))


def cells(width, num):
    return f"{num:0{width}b}"[::-1]


def group():
    identity = tuple(range(5))
    words = {identity: ""}
    todo = deque((identity,))
    while todo:
        p = todo.popleft()
        for i, g in enumerate(MOVES):
            r = tuple(g[j] for j in p)
            if r not in words:
                todo.append(r)
                words[r] = words[p]+str(i)
    return words


def formula(expr):
    """Use an integer for a variable index and a pair for NAND."""
    if isinstance(expr, int):
        if expr < 0:
            raise ValueError("negative index")
        return ["0", "0", expr, "0", expr]
    x, y = (formula(e) for e in expr)
    return ["1"]+x+list("11")+y+list("001")+x+list("0011")+y+["1"]


def issue(slots, w):
    w = binary(w)
    return "".join(c if isinstance(c, str) else (w[c] if c < len(w) else "0")
                   for c in slots)


def finite(ops, state=2):
    k = len(binary(ops))
    data = dock(15*k+80, 0, 1)
    for c in reversed(ops):
        b = int(c)
        tone = "".join(str((PINS[b] >> (2*t)) & 3) for t in range(13))
        data = _inverse(data, 13, tone.ljust(17, "0"))+cells(19, PACKETS[b])
    if len(data)+5 != 22929+4288*k:
        raise AssertionError("wrong patch size")
    return Row(data+cells(5, WORDS5[state]), 854+156*k-len(data), "01", WORDS[0])


def tick13(x):
    for _ in range(13):
        x ^= (x >> 1) | (x >> 2)
    return x


@lru_cache(maxsize=2)
def stamp(b):
    """Extend one cell west at a time by left permutivity."""
    w = PACKETS[b]
    z = w+(WORDS5[0] << 19)
    for _ in range(13288-19):
        z <<= 1
        z |= (tick13(z) ^ (z >> 19)) & 1
        z %= 1 << 26
        w = 2*w+(z & 1)
    if (w ^ (w >> 12238)) % (1 << 26):
        raise AssertionError("bad overlap")
    return cells(13288, w)


def repeated(b, state=0):
    w = stamp(b)
    return Row(w+cells(5, WORDS5[state]), -13288, w[:12238][::-1], "0")


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    steps: int
    register: int
    first: int | None
    periodic: bool


def check(row, j, ops, state, backend="auto", flip=None):
    probes, expected = [], []
    for k, c in enumerate(ops):
        b = int(c)
        probes.append((13*k, j-19, 24))
        expected.append(cells(19, PACKETS[b])+cells(5, WORDS5[state]))
        if flip is not None and k == flip:
            if state not in (0, 1):
                raise ValueError("flip requires state a or b")
            state ^= 1
        state = MOVES[b][state]
        j -= 6
    probes.append((13*len(ops), j, 5))
    expected.append(cells(5, WORDS5[state]))
    change = (13*flip, probes[flip][1]+23) if flip is not None else None
    machine, actual = sample(row, probes, backend, flip=change)
    if actual != expected:
        raise AssertionError(("incorrect register at step",
                              next(i for i, (a, b) in enumerate(zip(actual, expected)) if a != b)))
    return machine, state


def replay(ops, state=2, backend="auto"):
    row = finite(ops, state)
    j, t = 854+156*len(ops), 5529+1033*len(ops)
    name, end = check(row, j, ops, state, backend)
    _, found = first(row, MARKER, t+12, backend, site=-14)
    if found != (t if WORDS5[end] & 1 else None):
        raise AssertionError(("incorrect first report", found))
    if found is None:
        lock = sample(row, [(t+12, -32, 19)], backend)[1][0]
        if lock != "10"*9+"1":
            raise AssertionError("missing negative lock")
    return Result(name, len(row.data), len(ops), end, found, False)


def release(ops, steps, state=2, backend="auto", flip=None):
    """Release the computed value into the recurring zero instruction."""
    k = len(binary(ops))
    if steps < 0 or (flip is not None and not 0 <= flip < steps):
        raise ValueError("invalid step count or intervention")
    blocks = (1696*k+12237)//12238
    w = stamp(0)
    data = (w[:12238]*blocks+w)[19*k:]
    for c in reversed(ops):
        b = int(c)
        tone = "".join(str((PINS[b] >> (2*t)) & 3) for t in range(13))
        data = _inverse(data, 13, tone.ljust(17, "0"))[39:]+cells(19, PACKETS[b])
    row = Row(data+cells(5, WORDS5[state]), 6*k-len(data), w[:12238][::-1], "0")
    edit = None if flip is None else k+flip
    name, end = check(row, 6*k, ops+"0"*steps, state, backend, flip=edit)
    return Result(name, len(row.data), k+steps, end, None, True)


def repeat(b, steps, state=0, backend="auto", flip=None):
    if steps < 0 or (flip is not None and not 0 <= flip < steps):
        raise ValueError("invalid step limit or intervention")
    row = repeated(b, state)
    name, end = check(row, 0, str(b)*steps, state, backend, flip=flip)
    return Result(name, len(row.data), steps, end, None, True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops")
    parser.add_argument("--state", type=int, choices=range(5))
    parser.add_argument("--steps", type=int)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.release:
        if args.steps is None:
            parser.error("release requires --steps")
        print(release(args.ops, args.steps, 2 if args.state is None else args.state,
                      args.backend, args.flip))
    elif args.steps is None:
        if args.flip is not None:
            parser.error("a diagnostic requires --steps")
        print(replay(args.ops, 2 if args.state is None else args.state, args.backend))
    else:
        if args.ops not in ("0", "1"):
            parser.error("periodic stock requires a single instruction")
        print(repeat(int(args.ops), args.steps, args.state or 0, args.backend, args.flip))
