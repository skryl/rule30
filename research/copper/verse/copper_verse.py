"""Random access to the genuine first Script sweep and short calibration replays.

Neither the exponential ages nor the full Rule 30 boards for Script inputs
are materialized. The short replays below exercise the component identities.
"""
from typing import NamedTuple

from research.double_relay_bobbin_track.mirror.double_relay_bobbin_track_mirror import input_word, layout


class Visit(NamedTuple):
    bits: int
    depth: int
    index: int
    command: int
    head: int


def read(word, i):
    """A single binary letter of the complete shared substitution word."""
    if not 0 <= i < word.bits:
        raise IndexError(i)
    while word.children:
        for child in word.children:
            if i < child.bits:
                word = child
                break
            i -= child.bits
        else:
            raise AssertionError("packed word has a gap")
    return layout().bit(i % layout().N) if word.blocks else 0


def rank(depth, n, i):
    """Command carrying projection digit i. The initial length is n*2**depth."""
    if min(depth, i) < 0 or n % 2 != 1 or 4*i+2 >= n:
        raise ValueError("outside the nonempty odd last sweep")
    return 40*((1 << depth)-1)*n+20*n+8*(2*i+1)+1


def compiled(a, b, swap=False):
    """Direct Script/Mirror input, with the two counter orders sharing geometry."""
    if not 0 <= a < b:
        raise ValueError("expected two unequal nonnegative counters in order")
    w = input_word(b, a) if swap else input_word(a, b)
    deck = layout()
    stride, off = deck.lanes["even"]
    unit = w.bits & -w.bits
    if stride != 4*unit or w.bits // unit % 4 != 1:
        raise AssertionError("unexpected Script entry lane")
    depth = unit.bit_length()-1
    # The panel followed by 2**a X letters, then the held Y shadow.
    stem = (1 + (1 << a)) * (deck.N + 16*deck.B)
    if stem % stride:
        raise AssertionError("non-integral frame")
    i = stem//stride + 3 + 3*(13+2)
    k = rank(depth, w.bits//unit, i)
    return Visit(w.bits, depth, i, k, read(w, stride*i+off))


def appointment(reference, k, ages, start):
    """Use only two ages and the reference trace of rank k+1.

    reference accepts an absolute age. The two input signals at elapsed
    time t are its values at ages[0]+t and ages[1]+t, respectively.
    """
    first = int(ages[1] < ages[0])
    low = ages[first]
    d = ages[1-first]-low
    half = 2 << k
    if not 0 < d <= half:
        raise ValueError("expected distinct short ages")

    def f(t):
        return reference(low+t) ^ first

    begin = start + (half if f(start) else 0)
    gap = d & -d
    levels = (half // gap).bit_length()-1
    for j in reversed(range(levels)):
        mid = begin + (d << j)
        if not f(mid):
            begin = mid
    return begin
