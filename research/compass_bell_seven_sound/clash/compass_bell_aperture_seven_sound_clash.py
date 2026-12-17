"""Clash. Compare two disjoint fronts by monitoring 0010 on sites -3..0.

The rule runs on its own. Reading the operand and gate pins is optional.
The independent Rise source check is performed after the raw replay.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.compass_bell_seven_sound.meet.compass_bell_aperture_seven_sound_meet import INVERSE, east_field, east_width
from research.compass_bell.crest_rise.compass_bell_crest_rise import MARK, P, seed
from research.general.rule30.rule30 import binary
from research.watch_head_canal.overview.watch_head_canal import WALL


def west_width(m):
    return 533 * (19 + 129*m)


@lru_cache(maxsize=32)
def invert(m):
    """Return the defect bits in increasing spatial order, low site first."""
    if m < 0:
        raise ValueError("negative western count")
    steps = 232 + 1677*m
    medium = int((WALL * (23 + 129*m))[::-1], 2)
    # Initially the target is flipped at sites 6 and 7 in phase 11. Descending
    # distance i from this site has background column 41*11-7+i.
    diff, offset = 3, 444
    for _ in range(steps):
        prior = (offset - 40) % 533
        # One whole ordinary period past the current defect suffices.
        # A 010 in the target forces agreement on the preceding cell.
        size = (diff.bit_length() + 534 + 7) // 8
        mask = (1 << (8*size)) - 1
        target = ((medium >> offset) & mask) ^ diff
        carry = int(WALL[prior-1]) + 2*int(WALL[prior-2])
        preimage = bytearray(size)
        for i, byte in enumerate(target.to_bytes(size, "little")):
            preimage[i], carry = INVERSE[carry][byte]
        diff = int.from_bytes(preimage, "little") ^ ((medium >> prior) & mask)
        if diff >> (8*size-2) or not diff & 1:
            raise ValueError("preimage boundary mismatch")
        offset = prior
    # At time zero, diff bit 0 names 7-steps, the rightmost changed site.
    return int(f"{diff:b}"[::-1], 2), 7-steps-(diff.bit_length()-1)


def west_field(m, width):
    """Packed in increasing order, ending at site zero."""
    if width <= 0:
        raise ValueError("nonpositive field")
    delta, first = invert(m)
    background = int((WALL * ((width+532)//533))[:width], 2)
    offset = first + width - 1
    return background ^ (delta << offset if offset >= 0 else delta >> -offset)


def patch(m, n, padding=None):
    """The Lean encoding. Bit zero corresponds to its leftmost site."""
    if padding is not None and not (m <= padding and n <= padding):
        raise ValueError("padding does not fit")
    left = west_width(m if padding is None else padding)
    right = east_width(n if padding is None else padding)
    return 1-left, left+right, west_field(m, left) | (east_field(n) << left)


@dataclass(frozen=True)
class Pins:
    time: int
    west: int
    east: int
    same: int
    mark: int
    repeat: int


@dataclass(frozen=True)
class Result:
    pins: tuple[Pins, ...]
    alarm: int | None
    missing: int | None
    pulses: tuple[int, ...]
    edit: tuple[int, int] | None
    through: int


def replay(m, n, limit=None, flip=None):
    """Optional single diagnostic edit at absolute (tick, site)."""
    if m < 0 or n < 0:
        raise ValueError("negative count")
    if limit is None:
        limit = 259+1677*(m+n+1)
    if limit < 0:
        raise ValueError("negative tick limit")
    if flip is not None and (not 0 <= flip[0] <= limit or flip[1] not in (7, 8)):
        raise ValueError("edit requires a replay tick and site 7 or 8")
    low = -limit-8
    row = west_field(m, 1-low) | (east_field(n) << (1-low))
    pulses, frames = [], []
    alarm = missing = None
    for t in range(limit+1):
        if flip is not None and flip[0] == t:
            row ^= 1 << (flip[1]-low)
        cells = row >> (-4-low)
        if cells & 15 == 9:
            pulses.append(t)
            if not cells & 16 and missing is None:
                missing = t
        if cells >> 1 & 15 == 4:
            alarm = t
            break
        if t >= 232:
            offset = (t-232) % 1677
            if not offset:
                start, west, east = t, int(cells >> 10 & 3 == 3), cells >> 12 & 1
            elif offset == 3:
                same = cells >> 11 & 1
            elif offset == 7:
                mark = cells >> 11 & 1
            elif offset == 11:
                frames.append(Pins(start, west, east, same, mark, cells >> 9 & 1))
        row = (row << 1) ^ (row | (row >> 1))
    return Result(tuple(frames), alarm, missing, tuple(pulses), flip, t)


def population(word, power=False):
    w = binary(word)
    a, b = w.count("1"), w.count("0")
    if not power:
        return a, b
    if not a or not b or a & (a-1) or b & (b-1):
        raise ValueError("both populations must be powers of two")
    return a.bit_length()-1, b.bit_length()-1


def source(word, passes):
    """Execute every binary cyclic tag pop, stopping at the first mark."""
    tape = deque(seed(word))
    command = 0
    lengths = []
    for j in range(passes):
        lengths.append(len(tape))
        for _ in range(len(tape)):
            phase = command % len(P.rules)
            if tape.popleft() == "1":
                if phase == MARK:
                    return tuple(lengths), j, command
                tape.extend(P.rules[phase])
            command += 1
    return tuple(lengths), None, None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", help="signed walk, 1 for up and 0 for down")
    parser.add_argument("--power", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--flip", type=int, nargs=2, metavar=("TICK", "SITE"))
    parser.add_argument("--passes", type=int, default=5, help="source check only")
    args = parser.parse_args()
    result = replay(*population(args.word, args.power), limit=args.limit, flip=args.flip)
    for pin in result.pins:
        print(pin)
    print(f"alarm={result.alarm} missing={result.missing} pulses={len(result.pulses)}"
          f" through={result.through}")
    sizes, marked, command = source(args.word, args.passes)
    print(f"source lengths={sizes} marked_pass={marked} marked_command={command}")
