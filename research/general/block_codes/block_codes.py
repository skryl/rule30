"""Reconstruct the block-alphabet certificate or test a concrete binary code."""

import argparse
from functools import lru_cache
from itertools import product
from pathlib import Path

from research import REPO_ROOT

WIDTH = 320
PERIOD = 8
CLOCKS = (2, 4, 8, 16)
SURVEY = Path(REPO_ROOT, "Rule30", "BlockSurvey.lean")


def leading_states(width=WIDTH, period=PERIOD):
    """Candidates for the eventual left edge, low bit at the western end.

    A single seed suggests the list. The proof in BlockPalette and the
    kernel check in BlockSurvey establish it for every eastern continuation.
    """
    mask = (1 << width) - 1
    value = 1
    rows = set()
    for t in range(period * (width + 1)):
        if t >= period * width:
            rows.add(value)
        value = ((value << 2) ^ ((value << 1) | value)) & mask
    return tuple(sorted(rows))


def advance(east, ticks):
    """Move east at speed one. Bit 0 is immediately east of the cut."""
    for _ in range(ticks):
        east ^= (east >> 1) | (east >> 2)
    return east


def cross(west, east, ticks):
    """The two low bits face one another, with bit 0 nearest the cut.

    This is the physical step, split into two halves for bookkeeping.
    The bit at east index 0 drives *both* west 0 and west 1.
    """
    for _ in range(ticks):
        west ^= (west << 1) | (west << 2) | ((east & 1) * 3) | ((east >> 1) & 1)
        east ^= (east >> 1) | (east >> 2)
    return west


def depth(clock):
    """The first change from a single bit with a blank east."""
    changed = cross(1, 0, clock) ^ 1
    return (changed & -changed).bit_length() - 1


@lru_cache(maxsize=2048)
def action(clock, word):
    """Action on the short register below the first blank-induced change."""
    size = 1 << depth(clock)
    return tuple(cross(x, word, clock) % size for x in range(size))


def contacts(clock, edge, width=WIDTH):
    """All permitted actions found on one front, plus the blank action."""
    result = [action(clock, 0)]
    for _ in range(width // (2 * clock)):
        result.append(action(clock, edge % (1 << (2 * clock))))
        edge = advance(edge, clock)
    return result


def switch(tables, bit):
    """Find the shortest toggle on a test prefix, breaking ties by input.

    A second contact numbered zero would duplicate the encoding for a
    single action. For these four clocks no such pair is needed.
    """
    target = 1 << bit
    mask = 2 * target - 1
    for start in range(target):
        for i, table in enumerate(tables):
            if (start ^ table[start]) & mask == target:
                return start, i, 0
    for start in range(target):
        for i, first in enumerate(tables):
            for j in range(1, len(tables)):
                if (start ^ tables[j][first[start]]) & mask == target:
                    return start, i, j
    raise ValueError(f"missing toggle at bit {bit}")


def witnesses(clock, edge):
    """One 24-bit witness for each first-contact offset and target index."""
    row = 0
    size = depth(clock)
    for offset in range(2 * clock):
        tables = contacts(clock, edge << offset)
        for bit in range(size):
            start, first, second = switch(tables, bit)
            if max(start, first, second) >= 256:
                raise OverflowError("selector or register exceeds one byte")
            record = start | (first << 8) | (second << 16)
            row |= record << (24 * (size * offset + bit))
    return row


def definitions(clock, palette):
    clauses = [
        f"if z=0x{v:x} then\n      0x{witnesses(clock, v):x}"
        for v in palette
    ]
    body = "\n    else ".join(clauses)
    return f"""def every{clock} : Survey where
  clock := {clock}
  depth := {depth(clock)}
  base z :=
    {body}
    else 0

set_option maxRecDepth 5120 in
set_option maxHeartbeats 25000000 in
theorem covers{clock} : every{clock}.check edge=true := by decide +kernel

"""


def render():
    palette = leading_states()
    words = ",\n    ".join(f"0x{u:x}" for u in palette)
    header = f"""import Rule30.BlockSwitch

/-!
Finite witnesses for a left edge of 320 cells and four update intervals.
These data are checked against the Rule 30 equations by the Lean kernel.
-/
namespace Rule30.BlockCut.Checked

def edge : Palette where
  width := 320
  wait := 8
  words := [
    {words}]
  splits := [3,8,29]

set_option maxHeartbeats 4000000 in
theorem verified : edge.verify = true := by decide +kernel

"""
    return (header + "".join(definitions(p, palette) for p in CLOCKS)
            + "end Rule30.BlockCut.Checked\n")


def violation(words, ticks):
    """First illegal block on the eastward grid, or None if closed.

    Enumerate only as many adjacent tiles as needed to determine one
    output. A word is written in ordinary spatial order, west to east.
    """
    if ticks <= 0 or not words or not words[0]:
        raise ValueError("choose a positive time and nonempty words")
    width = len(words[0])
    if any(len(w) != width or set(w) - set("01") for w in words):
        raise ValueError("all words must have the same width and use 0 and 1")
    count = 1 + (2 * ticks + width - 1) // width
    choices = sorted(set(words))
    allowed = set(choices)
    for tiles in product(choices, repeat=count):
        packed = int("".join(tiles)[::-1], 2)
        output = advance(packed, ticks) % (1 << width)
        block = f"{output:0{width}b}"[::-1]
        if block not in allowed:
            return tiles, block
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="reconstruct and compare the certificate")
    mode.add_argument("--write", type=Path, help="write regenerated Lean source to this path")
    mode.add_argument("--tiles", nargs="+", help="try a small code, e.g. 000 101")
    parser.add_argument("--ticks", type=int, default=1)
    args = parser.parse_args()
    if args.tiles:
        try:
            example = violation(args.tiles, args.ticks)
        except ValueError as err:
            parser.error(str(err))
        if example:
            name, block = example
            print(f"Input {' | '.join(name)} gives the illegal first block {block}.")
        else:
            print("Every output block is legal on this eastward grid.")
        return
    text = render()
    if args.write:
        args.write.write_text(text, encoding="utf8")
    elif text != SURVEY.read_text(encoding="utf8"):
        raise SystemExit("Regenerated data differ from BlockSurvey.lean")
    else:
        print("All four certificate tables match BlockSurvey.lean.")
        for clock in CLOCKS:
            print(f"{clock:2d} ticks   {depth(clock)} low bits   "
                  f"{len(leading_states())*2*clock*depth(clock):4d} switches")


if __name__ == "__main__":
    main()
