"""Mirror width reconstruction and genuine Script projection by random access.

Actual compiled words remain packed. Calibration is tested independently
on small ranks and accepts both directions of the initial-age difference.
"""
from typing import NamedTuple

from research.copper.verse.copper_verse import appointment as distinct_appointment, rank, read
from research.double_relay_bobbin_track.mirror.double_relay_bobbin_track_mirror import input_word, layout


class Geometry(NamedTuple):
    smaller: int
    larger: int
    command: int
    position: int


def geometry(length):
    """Only the raw cyclic-tag length is available, never the two counters."""
    deck = layout()
    block = deck.N + 16*deck.B
    quotient, remainder = divmod(length - 8*input_word(0, 0).bits, 16*block)
    weight = quotient+2
    if remainder or weight < 2 or weight.bit_count() > 2:
        raise ValueError("not a Mirror width")
    i = (weight & -weight).bit_length()-1
    j = weight.bit_length()-1
    a, b = (j-1, j-1) if i == j else (i, j)
    stride, off = deck.lanes["even"]
    projection = ((1+(1 << a))*block)//stride + 3+3*(13+2)
    unit = stride//4
    depth = unit.bit_length()-1
    k = rank(depth, length//(8*unit), projection)
    return Geometry(a, b, k, stride*projection+off)


def inspect(word):
    """Random access requires the packed word at the computed position only."""
    q = geometry(8*word.bits)
    return q, read(word, q.position)


def appointment(reference, k, ages, start):
    """The degenerate bisection on coincident ages always selects high."""
    if ages[0] == ages[1]:
        return start if reference(ages[1]+start) else start+(2 << k)
    return distinct_appointment(reference, k, ages, start)
