"""Evolve a finite-state one-bit auxiliary sender alongside Rule 30."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.general.orbits.orbits import EXE, sample
from research.track.stack.track_stack import Receiver, Report
from research.track.stripe.track_stripe import install, locate
from research.track.singleton.track_singleton import body


@dataclass(slots=True)
class Row:
    """Bit-sliced rows with the low-bit coordinate moving west each tick.

    In these coordinates a west, self, east triple becomes left shift two,
    left shift one, no shift. Scan and sent are disjoint. High is a subset
    of sent. Warm is spatially uniform.
    """
    raw: int
    lamp: int
    armed: int
    warm: bool = False
    outlet: int = 0
    pulse: int = 0
    near: int = 0
    far: int = 0
    scan: int = 0
    sent: int = 0
    high: int = 0

    @classmethod
    def seed(cls, bits):
        x = int(bits[::-1], 2) << 1  # include the western marker
        return cls(x, (x >> 1) & ~(x | x << 1), (x << 1) & ~(x | x >> 1))

    def step(self):
        x = self.raw
        raw = (x << 2) ^ (x << 1 | x)
        lamp = self.lamp << 2
        if not self.warm:
            return Row(raw, lamp, self.armed, True, lamp)
        armed = (self.armed & x) << 1
        pulse = self.pulse | ((self.armed & ~x) << 1)
        near, far = self.near << 2, self.far << 2
        pending = lamp | self.scan
        first = pending & ~lamp & ~x
        second = pending & ~first & ~(x << 1)
        scan = pending & ~(first | second)
        sent = (self.sent & ~lamp) | first | second
        high = (self.high & ~lamp) | (first & near) | (second & far)
        return Row(raw, lamp, armed, True, self.outlet << 1, pulse,
                   near ^ first, far ^ second, scan, sent, high)

    def packet(self):
        return bool(self.outlet & self.high) if self.outlet & self.sent else None


def replay(tape, rules, until, backend="auto"):
    if until < 0:
        raise ValueError("negative horizon")
    initial = install(tape)
    tip = -locate(initial)
    # Independent scalar or AVX orbit check around the stationary outlet.
    engine, data = sample(initial, ((g, -tip-1, 4) for g in range(until+1)), backend)
    row, rx = Row.seed(initial.data), Receiver(rules)
    returns = deque([False]*tip)
    current = tape
    heads, completed = [], []
    trigger = opening = stop = None
    for g in range(until+1):
        bit = row.packet()
        arm = bool(row.outlet & row.pulse)
        if row.pulse and trigger is None:
            trigger = g-1  # physical low precedes the pulse by one tick
        if arm:
            assert opening is None
            opening = g
        assert (row.raw >> g) & 15 == int(data[g][::-1], 2)
        assert row.outlet == (1 << (g+1) if g else 0)
        assert arm == (g == 2*(tip+1)+1)
        assert (bit is not None) == (g >= 3 and g % 2 == 1)
        if bit is not None:
            a = g//2
            assert bit == (a//(a & -a) % 4 == 3)
        report = False
        for name, k, value in rx.tick(bit, arm):
            if name == "head":
                assert k == len(heads) and value == int(current[0])
                a = (body(current)+1) << (3*k)
                assert g == 2*a+k+1
                heads.append((g, -tip-k, value))
                current = current[1:]+(rules[k % len(rules)] if value else "")
            elif name == "done":
                assert k == len(completed)+1
                a = (body(current)+1) << (3*k)
                assert g == 2*a+k+1
                completed.append((g, -tip-k))
            elif name == "output":
                assert not current
                report = True
        returns.append(report)
        if returns.popleft():
            assert stop is None and g == completed[-1][0]-completed[-1][1]
            stop = g
        if g != until:
            row = row.step()
    return Report(engine, trigger, opening, heads, completed, stop, len(rx.cells))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66001)
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend))
