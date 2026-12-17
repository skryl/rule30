"""Read an unaged finite input through an auxiliary, unit-speed observer."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.cable.track_cable import Packet, Receiver
from research.track.singleton.track_singleton import body


def install(tape):
    n = len(binary(tape))
    if not n:
        raise ValueError("need a nonempty tape")
    return Row("100"+tape[::-1]+"0"*(n+1)+"1", -n-2)


class Sender:
    def __init__(self, literal=False):
        self.literal = literal
        self.known = set()
        self.base = []
        self.live = {}
        self.flight = {}

    def tick(self, g, tip, raw, reference):
        # Earlier reference pairs travel east at unit speed.
        # In the moving frame each is stationary at depth twice its birth tick.
        self.base.append(reference)
        if self.literal:
            self.flight = {x-1: p for x, p in self.flight.items()}
        if g:
            self.live[0] = 0
        following = {}
        for d, phase in self.live.items():
            expected = self.base[d//2]
            for i in (d, d+1):
                if raw[i] != expected[i-d]:
                    message = Packet(phase == 0, i not in self.known)
                    self.known.add(i)
                    site = tip-d
                    assert site >= 0
                    key = site if self.literal else g+site
                    assert key not in self.flight
                    self.flight[key] = message
                    break
                if i in self.known:
                    phase = (phase+1) % 3
            else:
                following[d+2] = phase
        self.live = following
        return self.flight.pop(0 if self.literal else g, None)


class Start:
    """A fixed eight-state counter per initial data bit."""

    def __init__(self, raw, n):
        self.want = [4+2*raw[-i] for i in range(n)]
        self.count = [0]*n
        self.pipe = [None]*n
        self.started = False

    def tick(self, packet):
        current = (packet, True) if packet is not None else None
        for i, want in enumerate(self.want):
            if current is not None:
                p, selected = current
                if selected:
                    current = p, self.count[i] == want
                    self.count[i] = (self.count[i]+1) % 8
            current, self.pipe[i] = self.pipe[i], current
        if current is None:
            return None
        p, selected = current
        self.started |= selected
        return p if self.started else None


class Report(NamedTuple):
    backend: str
    opening: int | None
    heads: list
    completions: list
    stop: int | None


def replay(tape, rules, until, backend="auto", width=64, literal=False):
    if width < 2 or until < 0:
        raise ValueError("invalid horizon or width")
    n = len(tape)
    initial = install(tape)
    tip = n+2
    while True:
        windows = []
        for g in range(until+1):
            windows.extend(((g, tip+g+1-width, width), (g, tip-g-1, 2)))
        engine, data = sample(initial, windows, backend)
        tx, boot, rx = Sender(literal), Start(initial, n), Receiver(rules)
        returns = deque([False]*n)
        current = tape
        heads, completed = [], []
        opening = stop = None
        for g in range(until+1):
            if any(d+1 >= width for d in tx.live):
                width *= 2
                break
            p = tx.tick(g, tip+g, data[2*g][::-1], data[2*g+1][::-1])
            assert (p is not None) == (g >= tip+2 and (g-tip) % 2 == 0)
            if p is not None:
                a = (g-tip)//2
                rank = (a & -a).bit_length()-1
                assert p == Packet(rank % 3 == 0, a == 1 << rank)
            wire = boot.tick(p)
            if wire is not None and opening is None:
                opening = g
                assert g == tip+2*(body(tape)+1)+n
            report = False
            for name, k, value in rx.tick(wire):
                if name == "head":
                    assert k == len(heads) and value == int(current[0])
                    a = (body(current)+2) << (3*k)
                    assert g == tip+2*a+n+k
                    heads.append((g, -n-k, value))
                    current = current[1:]+(rules[k % len(rules)] if value else "")
                elif name == "done":
                    assert k == len(completed)+1
                    a = (body(current)+1) << (3*k)
                    assert g == tip+2*a+n+k
                    completed.append((g, -n-k))
                elif name == "output":
                    assert not current
                    report = True
            returns.append(report)
            if returns.popleft():
                assert stop is None and g == completed[-1][0]-completed[-1][1]
                stop = g
        else:
            return Report(engine, opening, heads, completed, stop)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend, literal=args.literal))
