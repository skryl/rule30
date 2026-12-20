"""Replay the two endpoints of one pulse train.

The AVX runner measures the forward end directly. The rear is evaluated
by sweeping the raw input with packed inverse scans. Its ordinary Rule 30
date is exponential. Both schedules are external observations.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
import re

from research import REPO_ROOT
from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_growth import (
    HEADER, MARK, PULSE, START, decode, sweep,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

OPS = ("A-", "A+", ".", "B-", "B+")
WIDTH = 2619


@lru_cache(None)
def records(variant: str = "") -> tuple[int, ...]:
    """Use the literal words checked in Lean as the single data source."""
    path = REPO_ROOT / "Rule30" / f"BobbinRelayRailTwin{variant}.lean"
    words = tuple(int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]{100,}", path.read_text()))
    width = {"": WIDTH, "Live": 1648, "Select": 1687}[variant]
    if len(words) != (1 if variant else 5) or any(x >= 1 << width for x in words):
        raise ValueError(f"expected literal records in {path}")
    return words


def image(orders) -> Row:
    """Prepare operations once, followed by a repeating hold command."""
    bank = records()
    data = 0x3F1AD1
    for j, op in enumerate(orders):
        data |= bank[OPS.index(op)] << (26+WIDTH*j)
    n = 26+WIDTH*len(orders)
    return Row(f"{data:0{n}b}", 1-n, f"{bank[2]:0{WIDTH}b}"[::-1])


@dataclass(frozen=True)
class State:
    step: int
    a: int
    b: int

    @property
    def front(self):
        return 1770*self.step, -25-849*self.step

    @property
    def rear(self):
        n = 26 + WIDTH*self.step
        tick = (1 << n) - 15*(1+21*self.step)-1
        return tick, tick-(n-1)


def read(row: Row, steps: int, backend="auto"):
    """Recover both registers from raw cells without interpreting the orders."""
    if steps < 0 or row.start != 1-len(row.data) or len(row.data) < 26+steps*WIDTH or row.right != "0":
        raise ValueError("expected a full ray prefix ending at site zero and a blank right tail")
    requests = sorted((1770*j+15*r, j, r) for j in range(steps+1) for r in range(j+1))
    engine, values = sample(row, [(t, t-(25+WIDTH*j), 1) for t, j, _ in requests], backend)
    front = {}
    for (_, j, r), v in zip(requests, values, strict=True):
        if v == "0":
            front.setdefault(j, r)
    # Each bit in a plane represents one scan depth. Propagate the planes
    # across successive cuts, including the 26-ray header.
    depth = 15*(1+22*steps)+len(MARK)
    x = int(row.data, 2)
    planes = sweep((0, 0), x, 26, depth)
    x >>= 26
    out = []
    for j in range(steps+1):
        if j:
            planes = sweep(planes, x, WIDTH, depth)
            x >>= WIDTH
        if j not in front:
            raise ValueError("front marker missing in legal range")
        s = 15*(1+21*j)
        bits = tuple(v >> s for v in planes)
        mismatch = (bits[1] ^ masks(PULSE*(j+1))[1]) & ((1 << (15*j+1))-1)
        pos = (mismatch & -mismatch).bit_length()-1
        if pos < 0 or pos % 15 or tuple((v >> pos) & 16383 for v in bits) != masks(MARK):
            raise ValueError("rear marker missing in legal range")
        out.append(State(j, front[j], pos//15))
    return engine, out


def backdate(header: int, width: int, stock: int, length: int) -> Row:
    """Install a chosen suffix at tick 29. The header evolves independently."""
    x = header
    for _ in range(29):
        x = (x ^ ((x << 1) | (x << 2))) & ((1 << width)-1)
    n = width + length
    w = scans(x | (stock << width), n, 29)
    if (w & ((1 << width)-1)) != header:
        raise ValueError("preimage failed to recover header")
    return Row(f"{w:0{n}b}", 1-n)


def choice(bit: bool, backend="auto"):
    """Real tick 1154, site -573. One starting cell chooses 75 or 76."""
    head = (0xD4FBD22417668823470, 0xD4FBD22017668823470)[bit]
    row = backdate(head, 80, records("Live")[0], 1648)
    engine, (observed,) = sample(row, [(1154, -573, 1)], backend)
    return engine, int(observed)


def retained(bit: bool, length: int, edit=False, backend="auto"):
    """Each rear record adds eleven plus the retained bit. The edit is diagnostic."""
    if length < 0:
        raise ValueError("negative number of records")
    n = 86+1687*length
    block = records("Select")[0]
    stock = sum(block << (j*1687) for j in range(length))
    # Tick two has the complement at ray 28. At tick 29, ray 86
    # begins the first literal selector in the common material.
    x = HEADER[not bit] | (START << 44)
    head = scans(x, 86, 2)
    row = backdate(head, 86, stock, n-86)
    engine, (frame,) = sample(row, [(29, 30-n, n)], backend, flip=(2, -26) if edit else None)
    w = int(frame, 2)
    if w >> 86 != stock:
        raise ValueError("changed selector tape")
    depth = 15*(3+12*length)
    planes = sweep((0, 0), w, 86, depth)
    out = [decode(planes, 2)]
    for j in range(1, length+1):
        w >>= 86 if j == 1 else 1687
        planes = sweep(planes, w, 1687, depth)
        out.append(decode(planes, 2+12*j))
    return engine, out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", nargs="*", help="A+, A-, B+, B- or .")
    args = parser.parse_args()
    ops = args.op or ["A+", "B+", "B+", "A-", ".", "B-", "B-"]
    if any(op not in OPS for op in ops):
        parser.error("expected A+, A-, B+, B- or .")
    a = b = 0
    for op in ops:
        a += (op == "A+") - (op == "A-")
        b += (op == "B+") - (op == "B-")
        if min(a, b) < 0:
            parser.error("cannot subtract from zero")
    engine, states = read(image(ops), len(ops))
    print(f"Forward runner {engine}. Rear via inverse scans.")
    print("step   op   A   B   front zero probe (tick, site)")
    for op, state in zip(["start", *ops], states, strict=True):
        print(f"{state.step:4} {op:>5} {state.a:3} {state.b:3}   {state.front}")
    for bit in (False, True):
        v = [s.count for s in retained(bit, 3)[1]]
        print(f"Input {int(bit)} | front output {choice(bit)[1]} | rear selector counts {v}")


if __name__ == "__main__":
    main()
