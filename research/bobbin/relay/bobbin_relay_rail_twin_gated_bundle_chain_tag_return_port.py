"""Observe a weighted dividend, then its return on the same periodic stock.

The native replay starts at the register interface to keep the light cone
small. The first bank has a separate physical replay in chain_tag_return.
Only the initial interval and the periodic stock are supplied to orbit_fast.
"""

from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow import data
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag_return import (
    film, gate, marker, scheme,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class View(NamedTuple):
    time: int
    rays: int

    def window(self, sample_window):
        t, x, w = sample_window
        return self.time+t, self.time-self.rays+x, w


def digit(d, k):
    if d < 2 or d % 2 or k < 0:
        raise ValueError("expected a positive even radix and a natural slot")
    m = d//2
    return m*((k//d) % 2)+(k+1) % m


def port(g, d, k, a):
    if g <= 0 or a < 0:
        raise ValueError("invalid record count or word index")
    s = digit(d, k)
    slots = 2*d*(k+a+6)
    spare = g*(k+2*d*(k+5)+2*d-s)+(g*d-1)*a+k//d
    return View(30840*g*slots+15*spare, 45279*g*slots)


def lag(window, step):
    t, x, w = window
    return t+780+14850*step, x-340-6946*step, w


def compact():
    # A low first head, low generated head and an empty appendant.
    # Its front is 10, its rear is 0. The source starts on 00.
    spec = scheme(("",), 1)
    return Row(data(10), 408, film(spec))


def replay(*, backend="auto"):
    row = compact()
    # Pre-register all expected windows for this finite example. None
    # is a write. We validate both first lows before accepting the return.
    first = [gate(0, 2, 2, k) for k in range(5)]
    word = [marker(0, 2, 2, 4, a) for a in range(2)]
    rear = [lag(word[-1], i) for i in range(3)]
    view = port(2, 2, 4, 1)
    second = [view.window(gate(0, 2, 2, k)) for k in range(3)]
    scans = [first, word, rear, second]
    windows = sorted(p for line in scans for p in line)
    engine, bits = sample(row, windows, backend)
    at = dict(zip(windows, bits))
    groups = tuple("".join(at[p] for p in line) for line in scans)
    if groups != ("11110", "10", "001", "110"):
        raise ValueError(f"inconsistent register return: {groups}")
    return engine, len(row.data), len(row.left), groups, view, second[-1]


if __name__ == "__main__":
    print(replay())
