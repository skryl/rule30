"""One data bit per packet, a dynamic unary length and no mirror timer."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import binary
from research.track.next.track_next import Sender
from research.track.stripe.track_stripe import install, locate
from research.track.singleton.track_singleton import body


@dataclass(slots=True)
class Cell:
    mode: str = "empty"
    count: int = 0
    root: bool = False
    phase: int = 0
    high: bool = False

    def tick(self, rules, label, value, outlet, send, log):
        def start(bit, phase):
            assert self.mode != "empty"
            self.mode = "pop"
            self.phase = phase
            self.high = bit
            self.count = 1 if bit else 3
            log("head", int(bit))

        if label == "seed":
            assert self.mode in ("empty", "space")
            self.mode = "space"
            self.count = (self.count+1) % 8
            if not self.count:
                send(1, "seed")
        elif label == "allocate":
            assert self.mode == "empty"
            self.mode = "space"
            if value > 1:
                send(1, "allocate", value-1)
        elif label == "stop":
            if outlet:
                log("output")
            else:
                send(-1, "stop")
        elif label == "boot":
            start(value, 0)
        elif label in ("begin", "continue"):
            assert self.mode in ("empty", "space")
            self.root = label == "begin"
            bit, self.phase, amount, width = value
            if not amount:
                assert self.root
                log("done")
                if self.mode == "empty":
                    self.mode = "halted"
                    send(-1, "stop")
                else:
                    start(bit, self.phase)
            elif self.mode == "empty":
                # First unoccupied place is the new high-order stage.
                self.mode = "top"
                self.count = amount-int(not self.root)
                if width > 1:
                    send(1, "allocate", width-1)
            else:
                self.mode = "temp"
                self.count = 0
                send(1, "continue", value)
        elif label == "last":
            # Exactly two ticks after forwarding the previous group.
            assert self.mode == "temp" and self.count == 0
            self.mode = "finish"
            self.count = 8 if self.root else 7
        else:
            assert label == "bit"
            if self.mode == "pop":
                self.count -= 1
                if not self.count:
                    amount, width = rules[self.phase] if self.high else (0, 0)
                    send(1, "begin", (value, (self.phase+1) % len(rules), amount, width))
                    self.mode = "divide"
            elif self.mode in ("divide", "temp"):
                self.count = (self.count+1) % 8
                if not self.count:
                    send(1, "bit", value)
            elif self.mode in ("top", "finish"):
                self.count -= 1
                if not self.count:
                    if self.root:
                        log("done")
                        start(value, self.phase)
                    else:
                        self.mode = "space"
                        send(-1, "last")
            else:
                assert self.mode == "halted"


class Receiver:
    def __init__(self, rules):
        self.rules = tuple((body(binary(w)), len(w)) for w in rules)
        if not self.rules:
            raise ValueError("empty table")
        self.cells = {}
        self.next = {}
        self.active = False

    def tick(self, bit, trigger):
        now, self.next = self.next, {}
        if bit is not None:
            channel = "boot" if trigger else ("bit" if self.active else "seed")
            now.setdefault(0, {})[channel] = bit
            self.active |= trigger
        else:
            assert not trigger
        log = []
        for d, ports in now.items():
            def send(delta, label, value=None):
                assert delta in (-1, 1) and d+delta >= 0
                port = self.next.setdefault(d+delta, {})
                assert label not in port
                port[label] = value

            def record(name, value=None):
                log.append((name, d, value))

            cell = self.cells.setdefault(d, Cell())
            assert len(ports) == 1 or "stop" in ports
            for label, value in ports.items():
                cell.tick(self.rules, label, value, d == 0, send, record)
        return log


class Report(NamedTuple):
    backend: str
    trigger: int | None
    opening: int | None
    heads: list
    completions: list
    stop: int | None
    cells: int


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
            arm = start.popleft()
            if arm:
                assert p is not None
                opening = g
            wire = p.high if p is not None else None
            # Independent checks of sender outputs and timing.
            assert (p is not None) == (g > 0 and g % 2 == 0)
            if p is not None:
                a = g//2
                f = a & -a
                assert p.high == (a//f % 4 == 3)
            assert (opening is not None) == (g >= 2*(body(tape)+1))
            report = False
            for name, k, value in rx.tick(wire, arm):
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
            return Report(engine, trigger, opening, heads, completed, stop, len(rx.cells))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend, literal=args.literal))
