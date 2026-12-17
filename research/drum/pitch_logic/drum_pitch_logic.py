"""Replay a sequence of two-bit updates on one unedited Rule 30 orbit."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import re

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

ENTRY = (320585, 730185, 107593, 205897)
NAND = (2, 3, 2, 1)  # (a,b) -> (NAND(a,b),b)
IDENTITY = (0, 1, 2, 3)
OPEN = (0, 8, 8, 11, 16)
LIVE = (10, 11, 17, 8, 16)
DARK = (2, 3, 12, 2, 2)


@lru_cache(maxsize=1)
def tables():
    """Read just the command triples and recipes, never the predicted transitions."""
    root = REPO_ROOT.joinpath("Rule30")
    table = (root / "DrumPitchLogicTable.lean").read_text()
    triples = tuple(tuple(map(int, row)) for row in re.findall(
        r"\[(\d+),\s*(\d+),\s*(\d+)\]", table.split("def cmd ")[1].split("structure Link")[0]))
    source = (root / "DrumPitchLogicCompiler.lean").read_text()
    recipes = tuple(int(x, 16) for x in re.findall(
        r"0x[0-9a-fA-F]+", source.split("def recipe ")[1].split("def unpack")[0]))
    if len(triples) != 18 or len(recipes) != 256:
        raise ValueError("unexpected Lean command or recipe table")
    return triples, recipes


def commands(size, update):
    if size < 2 or len(update) != 4 or any(not isinstance(i, int) or i not in range(4) for i in update):
        raise ValueError("need R >= 2 and four two-bit outputs")
    triples, recipes = tables()
    packed = recipes[sum(i << (2*j) for j, i in enumerate(update))]
    suffix = tuple((packed >> (4*j)) & 15 for j in range(10))
    ops = OPEN + LIVE*(3*size-1) + DARK*(size-2) + suffix
    return tuple(q for op in ops for q in triples[op])


def script(size, program):
    """Include the first block after the final update to expose both lanes."""
    if size < 2:
        raise ValueError("expected R >= 2")
    return tuple(q for f in program for q in commands(size, f)) + tables()[0][0]


@lru_cache(maxsize=8)
def prefix(size, program, backend):
    west = strip(script(size, program))
    base = Row(west + f"{ENTRY[0]:020b}"[::-1], -7-len(west))
    first = base.start+17
    return first, sample(base, [(17, first, 5-first)], backend)[1][0]


def install(size, program, u, backend="auto", right="0"):
    if not isinstance(u, int) or u not in range(4):
        raise ValueError("expected a two-bit input")
    start, data = prefix(size, tuple(tuple(f) for f in program), backend)
    cells = list(data)
    cells[-1-start], cells[2-start] = f"{u:02b}"
    return Row("".join(cells), start, "0", right)


def check(row, size, program, u, backend="auto", *, drop=None, start=(0, 0),
          upstream=(), upstream_flip=None):
    """Check a supplied row against the expected control and physical contacts.

    A separate diagnostic may clear one high at an absolute block index.
    The opening group has a different path and is outside the diagnostic.
    """
    tick, origin = start
    if tick < 0 or 0 < tick < 17:
        raise ValueError("need the complete entry packet before a delayed start")
    seq = script(size, program)
    width = 20*size
    end = width*len(program)
    pins = [(39*k, -18*k-1, 6 if k % width == 0 else 1) for k in range(end+1)]
    lamps = {k: (39*k+8, -18*k-1, 1) for k in range(end) if k % 5 in (2, 4)}
    # A delayed installation supplies an actual incoming packet. A
    # start at tick zero instead sets two cells after the first two turns.
    first = 0 if tick else 2
    turns = [(13*i-17, -26-6*i, 19) for i in range(first, len(seq)-1)]
    packets = {k: (39*k-17, -18*k-7, 20) for k in range(0 if tick else width, end+1, width)}
    flip = upstream_flip
    if drop is not None:
        if drop not in lamps or not 5 <= drop % width < 15*size:
            raise ValueError("expected a lamp in a repeated live group")
        if flip is not None:
            raise ValueError("only one diagnostic intervention per run")
        t, x, _ = lamps[drop]
        flip = (tick+t, origin+x)
    relative = pins + list(lamps.values()) + turns + list(packets.values())
    windows = {(tick+t, origin+x, w): (t, x, w) for t, x, w in relative}
    points = sorted(set(windows).union(point for point, _ in upstream))
    name, answers = sample(row, points, backend, flip=flip)
    raw = dict(zip(points, answers))
    for point, expected in upstream:
        if raw[point] != expected:
            raise AssertionError(("upstream", point, raw[point], expected))
    reads = {local: raw[point] for point, local in windows.items()}
    for i, point in enumerate(turns, first):
        if int(reads[point][::-1], 2) != seq[i]:
            raise AssertionError(("command", i, reads[point], seq[i]))
    trace = []
    operand = u
    for k, p in enumerate(pins):
        j, i = divmod(k, width)
        bits = reads[p]
        if i == 0:
            observed = int(bits[0]+bits[3], 2)
            expected = u if j == 0 else program[j-1][operand]
            if observed != expected or int(bits[5]) != (k not in packets or observed != 3):
                raise AssertionError(("input", k, bits, expected))
            if k in packets and int(reads[packets[k]][::-1], 2) != ENTRY[observed]:
                raise AssertionError(("packet", k, reads[packets[k]], observed))
            trace.append(observed)
            operand = observed
        elif bits != "0":
            raise AssertionError(("pin", k, bits))
        if k in lamps:
            lit = i < 15*size and operand == (3 if i % 5 == 2 else 2)
            if int(reads[lamps[k]]) != lit:
                raise AssertionError(("lamp", k, reads[lamps[k]], lit))
            if k == drop:
                if not lit:
                    raise ValueError("cannot clear a low lamp")
                operand &= 1  # Predict the effect of the one diagnostic edit.
    return name, trace


def replay(size, program, u, backend="auto", right="0", *, drop=None):
    """Read each new operand back from the evolving row before checking it."""
    program = tuple(tuple(f) for f in program)
    row = install(size, program, u, backend, right)
    return check(row, size, program, u, backend, drop=drop)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--slots", type=int, default=4)
    parser.add_argument("--input", choices=("00", "01", "10", "11"))
    parser.add_argument("--drop", type=int, help="diagnostic high deletion at this block")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    if args.size < 2 or args.slots < 0:
        parser.error("expected R >= 2 and a nonnegative slot count")
    if args.drop is not None and args.input is None:
        parser.error("select an input for the diagnostic")
    try:
        for data in range(4) if args.input is None else [int(args.input, 2)]:
            name, trace = replay(args.size, [NAND]*args.slots, data, args.backend, drop=args.drop)
            print(name, " -> ".join(f"{v:02b}" for v in trace))
    except ValueError as error:
        parser.error(str(error))
