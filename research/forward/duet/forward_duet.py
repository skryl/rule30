"""Two forward observers with bounded-speed pair motion on the same Queue.

Each active pair uses two adjacent local bits and one regular right
half-row test. Its waiting partner follows a fixed transfer cadence.
There is no comparison of time cursors or storage of previous rows.
"""
from dataclasses import dataclass

from research.forward.duet.forward_tandem import Cursor, run
from research.forward.duet import forward_tandem


@dataclass(frozen=True)
class Contact:
    start: int
    arrival: int
    hit: int
    ray: int
    selected: int


def narrow(bits, d):
    """True if all ones fit in d+4 sites. Extra blank padding is harmless."""
    return len(bits.strip("0")) <= d+4


class Pair(Cursor):
    def __init__(self, row, d):
        super().__init__(row, d)
        self.ray = -2
        self.contacts = []

    def begin(self):
        self.mode = "ready"
        self.opening = self.tick

    def _sense(self):
        left, right = self._raw(self.ray-1, 2)
        if right == "1":
            if self.mode == "ready":
                self.arrival = self.tick
            if left == "0":
                self.mode = "chase"
                self.ray -= 2
                return
            selected = 1
        elif self.mode == "ready":
            return
        else:
            selected = 0
        self.mode = "left" if selected else "right"
        self.target = self.ray-selected
        self.contacts.append(Contact(self.opening, self.arrival, self.tick, self.ray, selected))

    def probe(self):
        remaining = self.p
        while remaining and self.mode in ("ready", "chase"):
            self._sense()
            self._elapse(1)
            remaining -= 1
        self._elapse(remaining)
        if self.mode in ("ready", "chase"):
            return False
        start = self.ray-int(self.mode == "left")
        return narrow(self._raw(start, self.d+2-start), self.d)


def observe(row, size, d, bound):
    return forward_tandem.observe(row, size, d, bound, Pair)


if __name__ == "__main__":
    run(Pair, __doc__)
