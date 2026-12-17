"""Recompute the six live cases and eight terminal packed certificates."""
from itertools import product

from research.general.recurrent_program.recurrent_program import CODE, CLOCK, _ground
from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.quad.two_feedback_quad import LEVELS, BOTH
from research.two_feedback.full.two_feedback_search import path


def setup(q, level):
    first, sizes, plan = path(q | (LEVELS[level] << 19), 121, 13)
    assert plan == "13333"
    size = sizes[-1]
    body = (first[-1] & ((1 << size)-1)) << 779
    return body | int(_ground(779), 2), size+779


def active():
    cases = [(0, 0), (0, 2)] + [(1, i) for i in range(4)]
    for z, level in cases:
        bits, size = setup(CLOCK if z else BOTH, level)
        middle, widths, plan = path(bits, size, 188)
        y = middle[-1]
        assert (y >> 577) & 1 == (z and level == 0)
        for e in (0, 1):
            end, kept, final = path(y ^ (e << 577), widths[-1], 345)
            high = (y >> 584) ^ (y >> 577) ^ e
            low = y >> 574
            new = (high & 1)*2 + (low & 1)
            assert new == ((level-z) % 4) ^ (2*e)
            assert kept[-1] >= 102 and end[-1] & MASK == LEVELS[new]
            yield z, level, e, plan, final


def terminal():
    for z, level in product((0, 1), range(4)):
        bits, size = setup(CODE["10" if z else "00"], level)
        end, kept, plan = path(bits, size, 533)
        expected = 3 if z and level else 1
        assert kept[-1] >= 102 and end[-1] & MASK == LEVELS[expected]
        yield z, level, plan


if __name__ == "__main__":
    for p in active():
        print("live", *p)
    for p in terminal():
        print("terminal", *p)
