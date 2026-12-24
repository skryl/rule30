"""Decide eventual alarms by composing finite functions on dyadic blocks.

The reader's input is None, or a packet (valuation modulo c, first visit).
No time horizon is supplied. Tables include a sticky bit for any earlier
report. A repeated stage with no report ends the search.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Result:
    fires: bool
    rank: int
    stages: int


def join(first, second):
    """The first word is consumed before the second word."""
    return tuple(second[q] for q in first)


def repeat(block, count):
    result = tuple(range(len(block)))
    while count:
        if count % 2:
            result = join(result, block)
        block = join(block, block)
        count //= 2
    return result


def solve(states, initial, step, alarm, base=1, colors=3, start=0):
    """Decide whether alarm(state) ever holds after any packet from start."""
    if min(states, colors, base) < 1 or start < 0 or not 0 <= initial < states:
        raise ValueError("invalid state space, clock, or starting position")

    def transition(packet):
        table = []
        for i in range(states):
            j = step(i, packet)
            if not 0 <= j < states:
                raise ValueError("transition out of range")
            table.extend((2*j+bool(alarm(j)), 2*j+1))
        return tuple(table)

    blank = transition(None)
    record = [transition((i, True)) for i in range(colors)]
    ordinary = [transition((i, False)) for i in range(colors)]

    # Open interval after a record and before the next one.
    def grow(block, phase):
        return join(join(block, ordinary[phase]), block)

    # Start at the first record whose time is at least the supplied offset.
    rank = ((start-1)//base).bit_length() if start else 0
    blocks = [repeat(blank, base-1)]
    for i in range(rank):
        blocks.append(grow(blocks[-1], i % colors))
    if rank == 0:
        prefix = repeat(blank, base-start)
    else:
        # [start, first record) is a suffix of the preceding open
        # interval. Peel off complete right halves, including each
        # middle packet, until only a string of blanks remains.
        length = (base << rank)-start
        prefix = tuple(range(2*states))
        for j in reversed(range(rank-1)):
            half = base << j
            if length >= half:
                prefix = join(join(ordinary[j % colors], blocks[j]), prefix)
                length -= half
        prefix = join(repeat(blank, length), prefix)
    phase = rank % colors
    current = record[phase][prefix[2*initial]]
    block = blocks[-1]
    seen = set()
    while not current % 2:
        stage = (phase, current, block)
        if stage in seen:
            return Result(False, rank, len(seen))
        seen.add(stage)
        current = record[(phase+1) % colors][block[current]]
        block = grow(block, phase)
        phase = (phase+1) % colors
        rank += 1
    return Result(True, rank, len(seen))


if __name__ == "__main__":
    for wanted in [(0, True), (2, False), (3, False)]:
        print(wanted, solve(2, 0, lambda q, p: int(p == wanted), bool, base=8, start=17))
