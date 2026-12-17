"""Feed the stationary external receiver from literal Rule 30 interruptions."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.track.cable.track_cable import Packet, Receiver
from research.general.rule30.rule30 import Row, binary
from research.track.singleton.track_singleton import body


def install(tape):
    if not binary(tape):
        raise ValueError("need a nonempty queue")
    length = body(tape)
    return Row("10"*(length//2)+"1", -length)


def locate(row):
    markers = [i for i in range(row.start, row.start+len(row.data))
               if row[i] and not row[i-1] and not row[i-2]]
    if len(markers) != 1:
        raise ValueError("expected one initial 001 marker")
    return markers[0]


class Sender:
    def __init__(self, literal=False):
        self.literal = literal
        self.known = set()
        self.live = {}
        self.flight = {}
        self.breaks = {}

    def tick(self, g, raw):
        if self.literal:
            self.flight = {x-1: p for x, p in self.flight.items()}
        if g:
            self.live[0] = 0
        following = {}
        for d, phase in self.live.items():
            for i in ((d-1, d) if d else (0,)):
                if raw[i] == "0":
                    message = Packet(phase == 0, i not in self.known)
                    self.known.add(i)
                    distance = g-d
                    assert distance >= 0
                    key = distance if self.literal else g+distance
                    assert key not in self.flight
                    self.flight[key] = message
                    self.breaks[g-d//2] = i
                    break
                if i in self.known:
                    phase = (phase+1) % 3
            else:
                following[d+2] = phase
        self.live = following
        return self.flight.pop(0 if self.literal else g, None)


class Impact(NamedTuple):
    age: int
    launch_x: int
    generation: int
    site: int
    value: int


class Report(NamedTuple):
    backend: str
    trigger: int | None
    opening: int | None
    heads: list
    completions: list
    stop: int | None
    impacts: list


def replay(tape, rules, until, backend="auto", width=64, literal=False):
    if width < 2 or until < 0:
        raise ValueError("invalid horizon or width")
    initial = install(tape)
    tip = -locate(initial)
    while True:
        windows = []
        for g in range(until+1):
            windows.extend(((g, g-tip+1-width, width), (g, 0, 1)))
        engine, data = sample(initial, windows, backend)
        tx, rx = Sender(literal), Receiver(rules)
        start = deque([False]*tip)
        returns = deque([False]*tip)
        current = tape
        heads, completed = [], []
        trigger = opening = stop = None
        for g in range(until+1):
            if any(d >= width for d in tx.live):
                width *= 2
                break
            p = tx.tick(g, data[2*g][::-1])
            send = trigger is None and data[2*g+1] == "0"
            if send:
                trigger = g
            start.append(send)
            if start.popleft():
                assert p is not None
                opening = g
            wire = p if opening is not None else None
            # Independent checks of sender outputs and timing.
            assert (p is not None) == (g > 0 and g % 2 == 0)
            if p is not None:
                a = g//2
                rank = (a & -a).bit_length()-1
                assert p == Packet(rank % 3 == 0, a == 1 << rank)
            assert (opening is not None) == (g >= 2*(body(tape)+1))
            report = False
            for name, k, value in rx.tick(wire):
                if name == "head":
                    assert k == len(heads) and value == int(current[0])
                    a = (body(current)+2) << (3*k)
                    assert g == 2*a+k
                    heads.append((g, -tip-k, value))
                    current = current[1:]+(rules[k % len(rules)] if value else "")
                elif name == "done":
                    assert k == len(completed)+1
                    a = (body(current)+1) << (3*k)
                    assert g == 2*a+k
                    completed.append((g, -tip-k))
                elif name == "output":
                    assert not current
                    report = True
            returns.append(report)
            if returns.popleft():
                assert stop is None and g == completed[-1][0]-completed[-1][1]
                stop = g
        else:
            # Independent audit only. No future samples or source
            # queue states are used in the observer.
            impacts = []
            for k, (g, _, b) in enumerate(heads):
                first = (g-k)//2
                third = first+2*(1 << (3*k))
                if third > until:
                    break
                if (third if b else first) not in tx.breaks:
                    break
                # Exactly one of the two interrupted rays stops at
                # the inspected depth. Its earlier counterpart at
                # age 2*8**k has already learned that same stop.
                d = tx.breaks[2 << (3*k)]
                m = (d+1)//2
                for a, expected in ((first, b), (third, 1-b)):
                    if a+m > until:
                        continue
                    x = a-tip-d
                    def read(t, p):
                        return int(data[2*t][width-1-(t-tip-p)])
                    assert read(a, x) == 1-expected
                    assert read(a, a-tip) and not any(read(a, i) for i in range(x+1, a-tip))
                    for r in range(m):
                        assert read(a+r, x+r) == 1-expected and read(a+r, a-tip-r)
                    value = read(a+m, x+m)
                    assert value == expected
                    impacts.append(Impact(a, x, a+m, x+m, value))
            return Report(engine, trigger, opening, heads, completed, stop, impacts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend, literal=args.literal))
