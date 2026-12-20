"""Arbitrary cascades of reset-on-test counters in ordinary Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit.grid_revisit_phase import lanes, relation
from research.general.grid_revisit.grid_revisit_phase_alarm import Dock, chain
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_deadline_proof import PLATE
from research.hidden_tile.follow.hidden_tile_follow_phase import CODE, SPAN, instructions, layers, pair
from research.hidden_tile.follow.hidden_tile_follow_unary import PLATES, fields
from research.hidden_tile.turn import hidden_tile_turn as turn


@dataclass(frozen=True)
class Block:
    op: str
    select: str = ""
    zero: str = ""
    one: str = ""

    @property
    def cost(self):
        return 7086+8650*len(self.select)

    @property
    def width(self):
        return 9426+11472*len(self.select)

    @property
    def phase(self):
        return 106+156*len(self.select)

    def section(self):
        if self.op not in PLATES:
            raise ValueError("use a unary opcode H, N, 0 or 1")
        slots = lanes(self.select, self.zero, self.one)
        bits = [0, 1, 0, 0, *instructions(*slots)]
        pieces = [f"{PLATE:0738b}"[::-1], f"{layers(1)[22]:01194b}"[::-1],
                  f"{fields(self.op)[1]:03789b}"[::-1]]
        for i, bit in enumerate(bits):
            pieces.append(f"{layers(bit)[(54+13*i)%34]:0{SPAN[bit]}b}"[::-1])
        return "".join(reversed(pieces))


def install(d, blocks, *, alarm=True):
    if d not in (0, 1):
        raise ValueError("initial control must be a bit")
    dock = Dock(sum(b.cost for b in blocks), 18)
    target = chain(dock) if alarm else ""
    j = dock.port
    for block in reversed(blocks):
        # Ignore only cells strictly west of the last report ray
        # in a short test. Both variants use identical control bits.
        if target:
            tone = "".join(str(pair(block.phase+t)) for t in range(block.cost))
            rewind = turn._inverse(target, block.cost, tone)
            target = rewind if alarm else rewind[-len(target):]
        target += block.section()
        j += block.width-block.cost
    cap = CODE["low"][1] if d else 0x688C17D48A74536ED
    return Row(target+f"{cap:068b}"[::-1], j-len(target), "01", "0"), dock, j


@dataclass(frozen=True)
class Report:
    engine: str
    sampled: tuple
    result: int
    date: int
    reports: tuple | None


def replay(d, blocks, *, flip=None, alarm=True, backend="auto"):
    row, dock, j = install(d, blocks, alarm=alarm)
    t, probes = 0, []
    for block in blocks:
        probes.append((t+1040, j-373, 1))
        t += block.cost
        j += block.cost-block.width
    if flip is not None and flip not in range(len(blocks)):
        raise ValueError("flip must identify a live block")
    decision = (t, j, 1)
    dates = [(s, -194, len(turn.MARKER)) for s in range(dock.date-1, dock.date+2)]
    windows = probes+[decision]+(dates if alarm else [])
    engine, values = sample(row, windows, backend, flip=None if flip is None else probes[flip][:2])
    read = dict(zip(windows, values, strict=True))
    # No part of this reference computation is supplied to the installer.
    for i, block in enumerate(blocks):
        if int(read[probes[i]]) != d:
            raise AssertionError(("wrong control", i, d))
        d ^= int(i == flip)
        q = {"H": d, "N": 1-d, "0": 0, "1": 1}[block.op]
        misses = 1-q + sum((hi if z == "1" else lo) == "0"
                           for z, lo, hi in zip(block.select, block.zero, block.one, strict=True))
        d = int(misses == 0)
    if int(read[decision]) != 1-d:
        raise AssertionError(("wrong terminal decision", read[decision], d))
    reports = None
    if alarm:
        reports = tuple(s for s, x, w in dates if read[s, x, w] == turn.MARKER)
        if reports != (dock.date,)*d:
            raise AssertionError(("incorrect alarm", reports))
    return Report(engine, tuple((*probe[:2], int(read[probe])) for probe in probes),
                  d, dock.date, reports)


def comparison(text):
    op, left, right = text.split(",")
    return Block(op, *relation(left, right))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", type=int, choices=(0, 1))
    parser.add_argument("blocks", type=comparison, nargs="+", help="e.g. H,01,01 N,0,1")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--alarm", action="store_true")
    args = parser.parse_args()
    print(replay(args.initial, args.blocks, flip=args.flip, alarm=args.alarm))
