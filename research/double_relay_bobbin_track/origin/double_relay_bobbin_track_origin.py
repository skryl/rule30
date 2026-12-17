"""Laboratory origin and two-column readout on Queue.

Replay small finite seeds with unbounded Python integers. The checksum
gets only the period, the proposed word and the measured column pairs.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program


def start(program, initial):
    board = Board(0, header(program))
    return board.header, board.P*launch(0, initial)+1


def samples(core, location, horizon):
    """Ordinary Rule 30, leftmost potential site location-t at tick t."""
    if min(location, horizon) < 0:
        raise ValueError("negative location or horizon")
    row = int(core[::-1], 2)
    for t in range(horizon):
        # A and B are the fixed laboratory sites 0 and 1.
        a = (row >> (t-location)) & 1 if t >= location else 0
        b = (row >> (t+1-location)) & 1 if t+1 >= location else 0
        yield (a, a | b)
        row = (row << 2) ^ ((row << 1) | row)


def pulse(stream):
    """One retained bit. No supplied tick or address."""
    seen = False
    for center, _ in stream:
        yield bool(center and not seen)
        seen |= bool(center)


def triangle(stream):
    """Westward triangular inverse, one bit column at a time."""
    n = len(stream)
    if not n:
        return 0
    a = sum(x << j for j, (x, _) in enumerate(stream))
    b = sum(y << j for j, (_, y) in enumerate(stream))
    value = a & 1
    mask = (1 << n)-1
    for j in range(1, n):
        mask >>= 1
        # On the first iteration b already contains (center | east).
        a, b = ((a >> 1) ^ (a | b)) & mask, a
        value |= (a & 1) << j
    return value


def elapsed(stream):
    return max(0, triangle(stream).bit_length()-1)


def rank(h):
    if h < 0:
        raise ValueError("negative elapsed strobes")
    n = 0
    while h & 1:
        n += 1
        h >>= 3
    return n


def prior(h):
    if h < 0:
        raise ValueError("negative elapsed strobes")
    bits = []
    while h & 1 and h % 8 != 7:
        bits.append("1" if h % 8 == 1 else "0")
        h >>= 3
    return "".join(bits)


def decode(number):
    if number < 0:
        raise ValueError("negative body")
    bits = []
    while number:
        if number % 8 not in (4, 6):
            raise ValueError("invalid Queue digit")
        bits.append("1" if number % 8 == 6 else "0")
        number >>= 3
    return "".join(bits)


@dataclass(frozen=True)
class Check:
    elapsed: int
    ordinal: int
    initial: str


def checksum(period, proposed, stream):
    """Assumes the supplied segment is long enough and starts at the
    stipulated moving snapshot. It does not authenticate that snapshot.
    """
    age = elapsed(stream)
    h, extra = divmod(age, period)
    if extra:
        raise ValueError("not a strobe")
    n = rank(h)
    return Check(age, n, decode(launch(3*n, proposed)-h-1))


def replay(initial, proposed, n, m, program=Program(("",))):
    """Construct two snapshot dates externally to test the checksum."""
    if not 0 <= n < m:
        raise ValueError("expected two increasing ordinals")
    core, location = start(program, initial)
    period = Board(0, header(program)).P
    first = period*launch(3*n, proposed)+1
    second = period*launch(3*m, proposed)+1
    if first < location:
        raise ValueError("first occurrence before release")
    width = (second-first+6)//7
    records = list(samples(core, location, first+width))
    if sum(pulse(records)) != 1 or not records[location][0]:
        raise AssertionError("wrong first high")
    segment = records[first:]
    result = checksum(period, proposed, segment)
    if result != Check(first-location, n, initial):
        raise AssertionError(result)
    if prior(result.elapsed//period) != initial[:n]:
        raise AssertionError("prefix mismatch")
    return result, width


if __name__ == "__main__":
    for w, v, n in (("0", "1", 0), ("1", "", 1), ("00", "", 2)):
        recovered, count = replay(w, v, n, n+1)
        print(f"proposed {v!r}, {count} fixed-site readings, {recovered}")
