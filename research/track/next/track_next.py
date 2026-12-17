"""Read the queue head on the opening sweep with one stored comparison bit."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.track.cable import track_cable as cable
from research.track.cable.track_cable import Packet
from research.track.stripe.track_stripe import install, locate
from research.track.singleton.track_singleton import body


class Sender:
    def __init__(self, literal=False):
        self.literal = literal
        self.known = {}
        self.live = {}
        self.flight = {}
        self.breaks = {}
        self.samples = {}

    def tick(self, g, raw):
        if self.literal:
            self.flight = {x-1: p for x, p in self.flight.items()}
        if g:
            self.live[0] = False
        following = {}
        for d, passed in self.live.items():
            for i in ((d-1, d) if d else (0,)):
                if not passed:
                    if raw[i] == "1":
                        continue
                    self.breaks[g-d//2] = i
                    if i in self.known:
                        passed = True
                        continue
                    self.known[i] = None
                    message = Packet(False, True)
                elif i in self.known:
                    if self.known[i] is None:
                        self.known[i] = raw[i]
                    message = Packet(self.known[i] == raw[i], False)
                    self.samples[g-d//2] = i
                else:
                    continue
                distance = g-d
                assert distance >= 0
                key = distance if self.literal else g+distance
                assert key not in self.flight
                self.flight[key] = message
                break
            else:
                following[d+2] = passed
        self.live = following
        return self.flight.pop(0 if self.literal else g, None)


class Cell(cable.Cell):
    """Latch the decision immediately. The first subsequent arrival
    is only a count event. Its high bit never enters the decision."""
    __slots__ = ("choice",)

    def tick(self, rules, port, outlet, send, log):
        before = self.state
        packet = port.get("packet") or port.get("begin", (None,))[0]
        if before == "listen" and packet is not None:
            port["packet"] = Packet(self.choice, packet.fresh)

        def report(kind, value=None):
            if kind != "head":
                log(kind, value)
        def forward(delta, name, value=True):
            if name == "begin":
                # The next command must retain the actual packet.
                _, phase, action = value
                value = packet, phase, action
            send(delta, name, value)

        super().tick(rules, port, outlet, forward, report)
        if self.state == "listen" and before != "listen":
            assert packet is not None and not packet.fresh
            self.choice = packet.high
            log("head", int(self.choice))


class Receiver(cable.Receiver):
    def __init__(self, rules):
        super().__init__(rules)
        self.cells = {0: Cell("boot")}

    def tick(self, packet):
        for d in self.next:
            if d not in self.cells:
                self.cells[d] = Cell()
        return super().tick(packet)


class Capture(NamedTuple):
    generation: int
    site: int
    reference: int
    raw: int
    head: int
    vertical_gap: int


class Report(NamedTuple):
    backend: str
    trigger: int | None
    opening: int | None
    heads: list
    completions: list
    stop: int | None
    captures: list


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
                f = a & -a
                assert p == Packet(a//f % 4 == 3, a == f)
            assert (opening is not None) == (g >= 2*(body(tape)+1))
            report = False
            for name, k, value in rx.tick(wire):
                if name == "head":
                    assert k == len(heads) and value == int(current[0])
                    a = (body(current)+1) << (3*k)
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
            captures = []
            for k, (g, _, b) in enumerate(heads):
                a = (g-k)//2
                f = 1 << (3*k)
                prior = 3*f
                e, d = tx.breaks[a], tx.samples[a]
                assert tx.breaks[prior] == e and tx.samples[prior] == d
                m = (d+1)//2
                assert prior+m <= a

                def read(t, depth):
                    return int(data[2*t][width-1-depth])

                value = read(a+m, d)
                ref = read(prior+m, d)
                assert (value == ref) == b
                for lag, expected in ((f, b), (3*f, 1-b)):
                    if a+m+lag <= until:
                        assert read(a+m+lag, d) == expected
                # The moving station at d crosses the same column
                # as the interruption after a positive lag d-e.
                t0 = (e+1)//2
                late = t0+d-e
                if a+late <= until:
                    assert not read(a+t0, e) and not read(prior+t0, e)
                    assert (read(a+late, d) == read(prior+late, d)) == b
                captures.append(Capture(a+m, a-tip-d+m, ref, value, b, d-e))
            return Report(engine, trigger, opening, heads, completed, stop, captures)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend, literal=args.literal))
