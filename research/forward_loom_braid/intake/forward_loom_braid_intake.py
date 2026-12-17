"""Run a moving Braid program into a stationary writer and one-site detector."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_braid.overview.forward_loom_braid import GATES
from research.forward_loom_braid.shelf.forward_loom_braid_shelf import evaluate, record
from research.forward_loom.probe.forward_loom_probe import weave
from research.forward_loom.rejoin.forward_loom_rejoin import lead
from research.forward_loom.seam.forward_loom_seam import commands, source
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary
from research.watch.program.watch_program import WALL, plan

MASK = 0x1878DF8FA88340D8F17F
SIDE = 0x2020040041088040000
TURN = 154


@lru_cache(maxsize=16)
def west(suffix):
    """Sites 1-size through 0 at intake. No operand or opcode input."""
    pairs = []
    for i in range(77):
        pairs.extend((((MASK >> i) & 1, (SIDE >> i) & 1), (1, 0)))
    pairs += [(c, 0) for c in plan(commands(binary(suffix)))]
    size = 31*(len(pairs)//2)
    encoded = weave(pairs, size, WALL*((size+154)//155))
    return "".join(map(str, encoded[::-1]))


def tape(target, code, backend):
    if not code:
        return target
    high = 0
    for op, pin in code:
        if op not in range(16) or pin not in (0, 1):
            raise ValueError("expected an opcode from 0 to 15 and a bit")
        high = _evolve((high << 22) | (GATES[op] ^ pin), 12)
    return preload(target+word(high, 22*len(code)), 12*len(code), (0,), backend)


@lru_cache(maxsize=64)
def program(op, backend):
    return tape("", [(op, 0)]+[(12, 0)]*4, backend)


def seed(op, a, b, suffix, *, before=(), east="", right="0", backend="auto"):
    """The fixed detector is at 0. An optional earlier program takes 12 ticks per gate.

    With earlier gates, the finite inverse covers the entire replay light cone.
    The infinite-left construction in Lean uses the exact inverse half-line.
    """
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("supply two bits")
    before = tuple(before)
    target = west(suffix)+program(op, backend)
    control = tape(target, before, backend)
    pin = 111+10*len(before)
    return Row(control+word(18+b+256*a, 9)+binary(east), pin-len(control),
               left="".join(map(str, WALL)), right=right)


@dataclass(frozen=True)
class Trace:
    backend: str
    start: int
    previous_gap: int | None
    operands: tuple[int, int]
    output: int
    held: int
    copies: tuple[int, ...]
    phase: int
    writes: int
    mark: int | None
    gap: int | None
    miss: int | None


def replay(op, a, b, suffix, *, before=(), east="", right="0", flip=False, backend="auto"):
    before = tuple(before)
    row = seed(op, a, b, suffix, before=before, east=east, right=right, backend=backend)
    start = 12*len(before)
    limit = TURN+20*(len(suffix)+1)+64
    windows = [(t, 0, 120+10*(len(before)-t//12) if t % 12 == 0 else 1)
               for t in range(start)]
    windows.extend((start+t, 0, 120 if t == 0 else 110 if 0 < t <= 60 and t % 12 == 0 else 14)
                   for t in range(limit+1))
    name, raw = sample(row, windows, backend=backend, flip=(start+12, 109) if flip else None)
    for i, (f, v) in enumerate(before):
        j = 111+10*(len(before)-i)
        if raw[12*i][j-22:j+9] != record(f, a, b, v):
            raise AssertionError(("earlier gate", i))
        a, b = evaluate(f, a, b), v
    cells = raw[start:]
    if cells[0][89:120] != record(op, a, b):
        raise AssertionError("intake operands")
    output = int(cells[12][109])
    if output != evaluate(op, a, b):
        raise AssertionError("gate output")
    held = output ^ int(flip)
    copies = tuple(int(cells[12+12*k][109-10*k]) for k in range(1, 5))
    if copies != (held,)*4:
        raise AssertionError(("copy", copies, held))
    earlier = next((t for t in range(start) if raw[t][0] == raw[t+1][0] == "0"), None)
    miss = next((t for t in range(1, limit+1, 2) if cells[t][0] == "0"), None)
    gap = next((t for t in range(limit) if cells[t][0] == cells[t+1][0] == "0"), None)

    # The source comparison happens only after sampling the raw orbit.
    slots, marked, _ = source(lead(held)+suffix)
    remaining = slots[63:]
    writes = 0
    for k, slot in enumerate(remaining):
        t = TURN+20*k
        phase = slot.phase//2
        bit = int(bool(slot.incoming))
        if cells[t+4][:3] != f"{bit}0{phase}" or int(cells[t+5][1]) != (phase ^ bit):
            raise AssertionError(("contact", k))
        if slot.emitted == "0001":
            if cells[t+20][:4] != "0001":
                raise AssertionError(("write", k))
            writes += 1
        elif slot.emitted == "11" and cells[t+20][3:5] != "11":
            raise AssertionError(("issue", k))
    expected = None if marked is None else TURN+20*len(remaining)
    if gap != expected or miss != (None if expected is None else expected+1):
        raise AssertionError(("timing", gap, expected))
    return Trace(name, start, earlier, (a, b), output, held, copies, int(cells[TURN+4][2]),
                 writes, marked, None if gap is None else start+gap,
                 None if miss is None else start+miss)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("suffix", nargs="?", default="0000111")
    p.add_argument("--opcode", type=int, default=7)
    p.add_argument("--a", type=int, default=1)
    p.add_argument("--b", type=int, default=1)
    p.add_argument("--before", nargs=2, action="append", type=int, metavar=("OP", "PIN"))
    p.add_argument("--east", default="")
    p.add_argument("--right", default="0")
    args = p.parse_args()
    for flip in (False, True):
        tr = replay(args.opcode, args.a, args.b, args.suffix, before=args.before or (),
                    east=args.east, right=args.right, flip=flip)
        print("flip at", (tr.start+12, 109), tr) if flip else print("ordinary", tr)


if __name__ == "__main__":
    main()
