"""Queue launches with an arbitrary word and a period-five left tail.

The observer receives the seed for calibration. It has unbounded
growing bands and cannot be used as a fixed local halt signal.
"""

import argparse

from research.compass_queue.overview.compass_queue import Observer, Pop, check, header, launch
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary


def mount(program, payload, keep=0):
    """Place increasing-site payload directly below the last retained tap."""
    if keep < 0:
        raise ValueError("negative tap index")
    payload = binary(payload)
    q = Board(0, header(program))
    width = q.distance(keep)
    upper = evolve(int(q.header[::-1], 2) << width, 1)
    bits = f"{upper:0{len(q.header)+width}b}"[::-1]
    return Row(payload+bits, -width-len(payload), "00111")


def encode(program, word, payload=None, keep=0, backend="auto"):
    """Evolve through launch. The installed tail has unchanged outward phase."""
    seed = mount(program, word if payload is None else payload, keep)
    q = Board(0, header(program))
    t = q.P*launch(0, word)
    start = seed.start-3*t
    _, (bits,) = sample(seed, [(t, start+t, len(q.header)-start)], backend)
    return seed, Row(bits, start, seed.left)


class Calibrated(Observer):
    """Locate each tap by the rightmost difference on the retained seed."""

    def __init__(self, row, seed, size, length):
        if seed.left != "00111":
            raise ValueError("expected period-five left tail")
        super().__init__(row, size, length)
        self.reference = Observer(seed, size, length)
        self.taps = {}

    def site(self, q, j):
        if j in self.taps:
            return self.taps[j]
        t = q.P << j
        width = 16
        while True:
            old = self.reference.window(0, -width, -1)
            new = self.reference.window(t, -width, -1)
            for i in range(len(old)-1, -1, -1):
                if old[i] != new[i]:
                    self.taps[j] = i-width
                    return i-width
            width *= 2

    def ray(self, q, t, j):
        r = self.site(q, j)
        raw = self.window(t, r, r+1)
        ref = self.reference.window(0, r, r+1)
        return str(int(raw != ref))

    def band(self, q, t, j):
        return self.window(t, self.site(q, j)+1, -1)

    def target(self, q, j):
        return self.reference.window(0, self.site(q, j)+1, -1)

    def wait(self, q, t, j, target=None):
        return super().wait(q, t, j, self.target(q, j) if target is None else target)

    def pop(self, q, t):
        j = 0
        while self.ray(q, t, j) == "0":
            j += 1
        if self.band(q, t, j) != self.target(q, j):
            raise AssertionError("invalid contact")
        a = self.wait(q, t, j)
        if self.ray(q, a, j+1) == "0":
            return Pop(t, j, a, "1", a)
        z = self.wait(q, a, j+1)
        bit = None if self.ray(q, z, j+2) == "1" else "0"
        return Pop(t, j, a, bit, z)

    def verify(self, backend="auto"):
        self.reference.verify(backend)
        return super().verify(backend)


def replay(program, word, steps=2, payload=None, keep=0, backend="auto"):
    if steps < 1:
        raise ValueError("nonpositive event bound")
    seed, row = encode(program, word, payload, keep, backend)
    obs = Calibrated(row, seed, len(program.rules), len(header(program)))
    events = []
    for _ in range(steps):
        event = obs.observe()
        events.append(event)
        if event.halted:
            break
    check(program, word, events)
    return obs.verify(backend), events, obs.taps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--payload")
    parser.add_argument("--keep", type=int, default=0)
    parser.add_argument("--steps", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    used, events, taps = replay(Program(tuple(args.rules.split(","))), args.word,
                                args.steps, args.payload, args.keep, args.backend)
    print(f"{used} verified {len(events)} events with taps {taps}")
    for event in events:
        print(event)
