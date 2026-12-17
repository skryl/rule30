"""Replay Meet from a finite patch. Sites -3 through 0 alone decide the alarm.

West is inverse-prepared using m and the periodic medium. East is an
ordinary launch at a position given by n. Neither reads the other.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET, WALL


def _byte(value, pair):
    """Given target bits from high sites down and two eastern preimage bits."""
    result = 0
    for j in range(8):
        bit = ((value >> j) & 1) ^ bool(pair)
        result |= bit << j
        pair = (2 * pair + bit) & 3
    return result, pair


INVERSE = tuple(tuple(_byte(i, p) for i in range(256)) for p in range(4))


def west_width(m):
    return 533 * (16 + 129*m)


def east_width(n):
    return 533*n + 98


@lru_cache(maxsize=32)
def invert(m):
    """Return the defect bits in increasing spatial order, low site first."""
    if m < 0:
        raise ValueError("negative western count")
    steps = 193 + 1677*m
    medium = int((WALL * (20 + 129*m))[::-1], 2)
    # Initially the target is flipped at site 7 in phase 11. Descending
    # distance i from this site has background column 41*11-7+i.
    diff, offset = 1, 444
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


def east_field(n):
    if n < 0:
        raise ValueError("negative eastern count")
    size = 533*n + 82
    plate = "".join(str(COLUMNS[-i % 533] & 1) for i in range(1, size+1))
    return (PACKET << size) | int(plate[::-1], 2)


def patch(m, n, padding=None):
    """The Lean encoding. Bit zero corresponds to its leftmost site."""
    if padding is not None and not (m <= padding and n <= padding):
        raise ValueError("padding does not fit")
    left = west_width(m if padding is None else padding)
    right = east_width(n if padding is None else padding)
    return 1-left, left+right, west_field(m, left) | (east_field(n) << left)


@dataclass(frozen=True)
class Sample:
    time: int
    phase: int
    head: int | None
    printed: str
    tape: str


@dataclass(frozen=True)
class Result:
    west: tuple[Sample, ...]
    east: tuple[Sample, ...]
    edit: int | None
    alarm: int | None
    missing: int | None
    pulses: tuple[int, ...]
    through: int


def _sample(row, low, t):
    """Local cursor and data pins. The optional length scan is passive."""
    def read(i):
        return row >> (i-low) & 1

    first, second = read(-3), read(-2)
    phase = (2 if second else 0) if first else (1 if read(-1) else 3)
    records = []
    for side, flag in enumerate((7, 16)):
        empty = not phase and read(flag)
        head = None if empty else first
        printed = f"{first}{second}" if not phase and not empty else ""
        # The residual count is the first nonperiodic candidate on this side.
        k = 0
        while True:
            i = 533*k + (16-phase % 2) if side else 7+phase-1677*k
            if i < low+t or i > low+row.bit_length()+533:
                raise ValueError("missing spatial endpoint")
            if read(i) != (COLUMNS[(41*(11+phase)-i) % 533] & 1):
                break
            k += 1
        tape = "0" * (phase % 2) + "10" * (k - (phase == 3))
        records.append(Sample(t, phase, head, printed, tape))
    return records


def replay(m, n, limit=None, release=False):
    """Run ordinary ticks. Optionally clear the first western exhaustion flag."""
    if limit is None:
        limit = 259 + 1677*n
    if limit < 0:
        raise ValueError("negative tick limit")
    # All requested cells are strictly inside this finite dependency cone.
    low = -max(limit + 8, 193 + 1677*m + 8)
    row = west_field(m, 1-low) | (east_field(n) << (1-low))
    sample_at = 193
    west, east = [], []
    alarm = missing = edit = None
    pulses = []
    for t in range(limit+1):
        if t == sample_at:
            a, b = _sample(row, low, t)
            west.append(a)
            east.append(b)
            if a.head is None or b.head is None:
                sample_at = None
                if release and a.head is None:
                    row ^= 1 << (7-low)
                    edit = t
            else:
                sample_at += 1674 if a.phase == 3 else 1
        window = row >> (-4-low) & 31
        if alarm is None:
            if window & 15 == 9:
                pulses.append(t)
                if window < 16 and missing is None:
                    missing = t
            if window >> 1 == 4:
                alarm = t
        row = (row << 1) ^ (row | (row >> 1))
    return Result(tuple(west), tuple(east), edit, alarm, missing, tuple(pulses), limit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--limit", type=int)
    parser.add_argument("--release", action="store_true")
    args = parser.parse_args()
    result = replay(args.m, args.n, args.limit, args.release)
    for west, east in zip(result.west, result.east):
        print(f"{west.time:8}  {west.phase}  {west.tape or '-'}  {east.tape or '-'}"
              f"  {west.printed or '-'}  {east.printed or '-'}")
    print(f"release={result.edit} alarm={result.alarm} missing={result.missing}"
          f" clock_pulses={len(result.pulses)} through={result.through}")
