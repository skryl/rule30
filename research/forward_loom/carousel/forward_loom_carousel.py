"""Recompute a Rule 110 layer from repeated raw inputs and feed the next layer."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import findall

from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.hidden_tile.holly.hidden_tile_holly import COMMANDS, packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def _witnesses():
    root = REPO_ROOT/"Rule30"
    tables = []
    for suffix in ("", "Logic"):
        src = (root/f"ForwardLoomCarousel{suffix}.lean").read_text()
        tables.extend(findall(r'"([012]+)"', src))
    if len(tables) != 16:
        raise ValueError("expected the sixteen command strings from Carousel")
    return tuple(tuple(q for d in s for q in COMMANDS[int(d)]) for s in tables)


_TABLE = _witnesses()
TURN, SOLVE, ERASE, YES, NO, SWAP, MIX, UNMIX = _TABLE[8:]
SWEEP = tuple(q for k in range(4) for q in _TABLE[k]+COMMANDS[0]+_TABLE[k+4])
GATE = (SWEEP+TURN)*3+SOLVE


def both(x, y):
    return (SWAP+x+SWAP+MIX+y+UNMIX)*2


def source(bits, depth):
    """A depth-d cone has 2*d+1 raw bits. Only leaves inspect data."""
    if not depth:
        return YES if bits[0] == "1" else NO
    a = source(bits[:-2], depth-1)
    b = source(bits[1:-1], depth-1)
    c = source(bits[2:], depth-1)
    return c+b+both(a+YES, both(b, c))


def latency(depth):
    t = 57
    for _ in range(depth):
        t = 12*t+1854
    return t


def instructions(bits, depth):
    if not isinstance(depth, int) or depth < 0 or len(binary(bits)) < 2*depth+3:
        raise ValueError("supply at least 2*depth+3 bits and a nonnegative depth")
    span = 2*depth+1
    for index in range(len(bits)-span+1):
        yield from source(bits[index:index+span], depth)
        yield from TURN if index < 2 else GATE+ERASE


@lru_cache(maxsize=4)
def board(bits, depth=1, backend="auto"):
    tape = load(tuple(instructions(bits, depth)), "", backend)
    return Row(tape+packet(0), -len(tape))


def date(depth, k):
    t = latency(depth)
    return 3*t+142+k*(t+1806)


def tap(start, digit, pending):
    k = start+575*digit+126*pending+71
    return 13*k, 7-6*k


def windows(start):
    for offset in (4, 6, 7):
        yield 13*start, offset-6*start, 1
    for digit in range(3):
        for pending in range(4):
            yield (*tap(start, digit, pending), 1)
    end = start+1767
    for offset in (4, 6, 7):
        yield 13*end, offset-6*end, 1


@dataclass(frozen=True)
class Trace:
    backend: str
    first: str
    second: str
    locations: tuple[tuple[int, int], ...]
    edits: tuple[tuple[int, int], ...]


def interventions(start, old, new):
    if len(binary(new)) != 3:
        raise ValueError("the replacement must have exactly three bits")
    state = old
    for digit, bit in enumerate(new):
        if state[0] != bit:
            yield tap(start, digit, int(state[1:], 2))
        state = state[1:]+bit


def update(bits):
    return "".join(str(rule110(*map(int, bits[k:k+3]))) for k in range(len(bits)-2))


def replay(bits, depth=1, *, edit=None, backend="auto"):
    """Sample a single Rule 30 orbit. Optional edit=(window, new_triple)."""
    row = board(bits, depth, backend)
    starts = [date(depth, k) for k in range(len(bits)-2*depth-2)]
    edits = ()
    if edit is not None:
        k, new = edit
        if k not in range(len(starts)):
            raise ValueError("window is outside the simulated interval")
        _, data = sample(row, list(windows(starts[k]))[:3], backend)
        edits = tuple(interventions(starts[k], "".join(data), new))
    name, data = sample(row, (v for t in starts for v in windows(t)), backend, flips=edits)
    reference = bits
    for _ in range(depth):
        reference = update(reference)
    first, second, locations = "", "", []
    for k, t in enumerate(starts):
        chunk = "".join(data[18*k:18*k+18])
        first += chunk[:3] if k == 0 else chunk[2]
        state = reference[k:k+3]
        if chunk[:3] != state:
            raise AssertionError(("entrance", k, chunk[:3], state))
        for digit in range(3):
            for pending in range(4):
                if chunk[3+digit*4+pending] != state[0]:
                    raise AssertionError(("pin", k, digit, pending))
                if tap(t, digit, pending) in edits:
                    state = str(1-int(state[0]))+state[1:]
            state = state[1:]+state[0]
        if edit and edit[0] == k:
            if state != edit[1]:
                raise AssertionError("intervention failed")
            reference = reference[:k]+state+reference[k+3:]
        if chunk[-3:] != state[1:]+update(state):
            raise AssertionError(("output", k))
        second += chunk[-1]
        locations.append((13*(t+1767), 7-6*(t+1767)))
    return Trace(name, first, second, tuple(locations), edits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00101")
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--replace", help="set the first triple in a diagnostic copy")
    args = parser.parse_args()
    print(replay(args.bits, args.depth, edit=(0, args.replace) if args.replace else None))
