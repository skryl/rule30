"""Prefix census and contact bounds during the first compiled seek sweep.

The complete Script source uses packed random access. Exponents of the
physical dates are reported symbolically, never materialized at that scale.
"""
from functools import cache
from typing import NamedTuple

from research.copper.scale.copper_scale import geometry
from research.copper.verse.copper_verse import read
from research.double_relay_bobbin_track.mirror.double_relay_bobbin_track_mirror import layout


class Window(NamedTuple):
    phase_five: int
    writing: int
    count: int
    length: int
    exponent: int


def prefix(word, step, count):
    """Count highs in the first count positions sampled at stride step."""
    deck = layout()

    @cache
    def visit(u, first, stop):
        if not u.blocks or stop <= first:
            return 0
        if not u.children:
            n, r = divmod(stop, deck.N)
            value = n*deck.prior_ones(step, first)
            if r > first:
                if r > 1000*step:
                    raise ValueError("position is outside the short translated frame")
                value += sum(deck.bit(i) for i in range(first, r, step))
            return value
        value = 0
        for part in u.children:
            value += visit(part, first, min(stop, part.bits))
            if stop <= part.bits:
                break
            first = (first-part.bits) % step
            stop -= part.bits
        return value

    value = visit(word, 0, step*count)
    visit.cache_clear()
    return value


def span(size, i, count, payload):
    return 8*(size-i)+12*i+8*payload*count


def interval(word):
    """Compute L at K+7 directly from the projected first-generation prefix."""
    deck = layout()
    q = geometry(8*word.bits)
    step = 4*deck.B
    i = q.position//step + 1
    if read(word, i*step):
        raise AssertionError("phase-four high missing")
    count = prefix(word, step, i)
    size = (word.bits+step-1)//step
    length = span(size, i, count, deck.N-1)
    return Window(q.command, q.command+7, count, length, q.command+7+length)
