"""Length-calibrated odd strobe multipliers for the Loom moving panel.

Trial dates are absolute in units of the original strobe period.
An edited age changes an initial row. It need not change just one cell.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import evolve
from research.forward_loom.depth.forward_loom_depth import raw
from research.forward_loom.ratio.forward_loom_ratio import plan
from research.general.sparse_tag.sparse_tag import frame


@dataclass(frozen=True)
class Trial:
    order: int
    date: int
    value: int


def compile_rate(q, command, trials):
    if not 0 <= command < len(q.slots):
        raise ValueError("missing site")
    pivot = 3*command+1
    top = int(q.clock.row.data[::-1], 2) >> (q.slots[command]-q.clock.row.start)
    rate = 1
    limit = pivot-3
    for tr in reversed(trials):
        if (not 0 <= tr.order < limit or tr.value not in (0, 1) or
                tr.date <= 0 or tr.date & -tr.date != 1 << tr.order):
            raise ValueError("requests need increasing distinct feasible orders")
        ticks = q.clock.period*((rate*tr.date) % (2 << pivot))
        if evolve(top, ticks) & 1 != tr.value:
            rate += 1 << (pivot-tr.order)
        limit = tr.order
    return rate


def negative(u, m):
    if not 0 <= m <= 2*u or u < 1:
        raise ValueError("arm outside layout")
    return frame("U")*m+frame("D")+frame("U")*m+frame("D")*(4*u-2*m)+frame("E")


def lag(index, command):
    return (1 << (3*index+4)) - (1 << (3*command+1))


def requests(length):
    p = plan(length)
    u = length//56
    for m in range(2*u+1):
        yield Trial(42*m+4, launch(0, negative(u, m))+p.age, 0)
    rank = launch(0, raw(3*u, u, 0))+p.age
    for i in range(length+1, p.index-1):
        yield Trial(3*i+1, rank+lag(p.index, i), 0)
