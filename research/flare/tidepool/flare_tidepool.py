"""A stationary Rule 30 column with an input-independent Flare receiver.

All inputs are copied literally after the same prefix at an appointed tick.
The prefix depends on the tick. The east half-line evolves autonomously.
"""
from research import REPO_ROOT
import argparse
from dataclasses import dataclass
from pathlib import Path
import re

from research.flare.first.flare_first import bit, step
from research.flare.pin.flare_pin import KEY, place, prepare
from research.general.orbits.orbits import first, sample
from research.penta.visits.penta_visits import table
from research.general.rule30.rule30 import Row, binary

ROOT = REPO_ROOT
WEST = "01011000"
DRIVE = "01111111101"
WINDOWS = (2, 4, 6, 8)


def certificates():
    """Check the eleven-phase invariant against both possible next east bits."""
    proof = (ROOT/"Rule30/FlareTidepool.lean").read_text().split("def low")[0]
    mask = [set(map(int, re.findall(r"<<< (\d+)", line)))
            for line in proof.splitlines() if "<<<" in line]
    if len(mask) != 11 or mask[0] != {26+(v << 8) for v in range(8)}:
        raise AssertionError("incorrect admission set")
    for i, cells in enumerate(mask):
        p = 135+39*i
        lower = {v % 64 for v in cells}
        if len(lower) != 1 or (next(iter(lower)) >> 5) != int(DRIVE[i]):
            raise AssertionError(("control prefix", i))
        possible = {(v >> 6) & 1 for v in cells}
        if possible != ({0, 1} if i in WINDOWS else {int(i == 10)}):
            raise AssertionError(("unexpected output phases", i))
        for v in cells:
            if not bit(p-1) and v % 2 != bit(p):
                raise AssertionError(("western clock", i))
            for right in (0, 1):
                u = step(bit(p-1) | (v << 1) | (right << 12)) % 2048
                if u not in mask[(i+1) % 11]:
                    raise AssertionError(("open transition", i, v, right))
    return sum(map(len, mask))


def trace(raw, through):
    """Activity at the first free site, including the initial zero."""
    x = int(binary(raw)[::-1] or "0", 2) << 2
    output = bytearray()
    for t in range(through+1):
        output.append(48+(x & 1))
        x = step(int(DRIVE[t % 11]) | (x << 1))
    return output.decode("ascii")


def prefix(t):
    """Prepare one common western strip, without a parameter for raw data."""
    if t < 0 or t % 11 not in WINDOWS:
        raise ValueError("the receiver opens at 2, 4, 6 or 8 modulo 11")
    blank = "".join(str(bit(135+i)) if i < 0 else WEST[i] for i in range(6-t, 8))
    x = prepare(int(blank[::-1], 2), t)
    return Row(x.data.ljust(place(t)+2-x.start, "0"), x.start, x.left)


def install(west, raw):
    return Row(west.data+binary(raw), west.start, west.left)


@dataclass(frozen=True)
class Result:
    tick: int
    site: int
    contact: int
    through: int
    first_pair: int | None
    flipped: int | None
    backend: str


def run(west, raw, t, backend="auto"):
    """Check all pre-contact readings and intervened detector responses."""
    a = place(t)
    row = install(west, raw)
    if row.start+len(west.data) != a+2:
        raise ValueError("wrong receiver prefix")
    windows = [(0, a+2, len(raw)+1)]
    windows += [(i, a, 1) for i in range(t+1)] + [(t, a-9, 10)]
    name, values = sample(row, windows, backend)
    out = trace(raw, t)
    if values[0] != raw+"0" or "".join(values[1:-1]) != out or values[-1] != KEY+out[-1]:
        raise AssertionError("stationary history or port mismatch")
    end = t+2*a-3
    _, normal = first(row, "00", end, name, site=2, vertical=True)
    _, flipped = first(row, "00", end, name, site=2, vertical=True, flip=(t, a))
    if (normal, flipped) != ((end, None) if out[-1] == "1" else (None, end)):
        raise AssertionError(("clock", normal, flipped))
    return Result(t, a, int(out[-1]), end, normal, flipped, name)


def tape(switches, erasers):
    if len(binary(switches)) != 3:
        raise ValueError("expected three literal switches")
    return ("".join(b+"0000" for b in switches)+"0"*25+
            "".join(("000"+e+"0")*5 for e in binary(erasers)))


def queue(west, switches, erasers, backend="auto"):
    raw = tape(switches, erasers)
    end = len(raw)+5*erasers.count("1")
    program = table("3")
    states = list(program.states(raw, end+90))
    generated = states[len(raw)][1]
    dead = not states[-1][1]
    if dead != (switches == "000") or (dead and len(states) != end+1):
        raise AssertionError("unexpected exhaustion")
    result = run(west, raw, 41, backend)
    if result.contact != dead or generated.startswith("1") == dead:
        raise AssertionError("queue report")
    return result


def late(offset, t, backend="auto"):
    """A one-bit edit far to the east. Find its first effect at the same site."""
    west = prefix(t)
    a = "0"*(offset+1)
    b = "0"*offset+"1"
    first_a, first_b = trace(a, t), trace(b, t)
    if first_a[:-1] != first_b[:-1] or first_a[-1] == first_b[-1]:
        raise AssertionError("unexpected first divergence")
    return run(west, a, t, backend), run(west, b, t, backend)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--late", action="store_true", help="late changes after 500-site and 2,000-site blank gaps")
    args = cli.parse_args()
    print("certified states", certificates())
    west = prefix(41)
    for b in range(8):
        switches = f"{b:03b}"
        print(switches, queue(west, switches, "10110", args.backend))
    if args.late:
        for gap, t in ((500, 1344), (2000, 5623)):
            for x in late(gap, t, args.backend):
                print(x)


if __name__ == "__main__":
    main()
