"""Run the external nearest-neighbor observer alongside an unedited Rule 30 orbit.

A cell consumes its own raw bit and local channel arrivals. It may send
messages only to itself or a neighbor for the following microtick.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import binary
from research.track.needle.track_needle import prepare
from research.track.singleton.track_singleton import body
from research.track.station.track_station import prime


@dataclass(slots=True)
class Cell:
    known: bool = False
    boot: bool = False
    front: int | None = None
    low: int | None = None
    awake: bool = False
    echo: bool = False
    wait: int | None = None
    left: int = 0
    replies: int = 0
    mirror: bool = False

    def update(self, rules, raw, port, outlet, detector, send, log):
        """The local rule receives no coordinates or time counters."""
        response = "reply" in port
        wake = "wake" in port
        if "cancel" in port:
            assert not wake
            self.awake = False
            send(1, "cancel")
        if wake:
            self.awake = not self.known
        if "scan" in port:
            mode, phase = port["scan"]
            if self.echo:
                self.echo = False
                assert not response
                response = True
                log("second")
            if self.boot:
                self.boot = False
            elif self.front is not None:
                assert mode == "free" and raw
                mode, phase, self.front = "choose", self.front, None
            elif self.low is not None:
                assert mode == "free" and raw
                mode, phase, self.low = "zero", self.low, None
            elif mode == "choose" and self.known:
                log("head", int(raw))
                if raw:
                    mode = "one"
                else:
                    self.low = phase
                    mode = "free"
            if raw:
                send(1, "scan", (mode, phase))
            else:
                assert mode != "choose"
                new = not self.known
                self.known = True
                if new:
                    log("fresh")
                if mode in ("one", "zero"):
                    next_phase = (phase+1) % len(rules)
                    extra = rules[phase] if mode == "one" else None
                    if extra is None:
                        log("done")
                        if new:
                            send(-1, "stop")
                            log("launch")
                        else:
                            self.front = next_phase
                    else:
                        assert self.wait is None and not wake and not self.awake
                        self.wait, self.left, self.replies = next_phase, extra, 0
                        port["slow"] = (0, extra == 0)
                        log("write")
                        if new:
                            self.awake = True
                        else:
                            wake = True
                if new and self.awake:
                    assert not response
                    response = True
                    self.echo = True
                    self.awake = False
                    log("first")
                    if self.wait is None:
                        send(1, "cancel")
                    wake = False
        if wake:
            send(1, "wake")

        if response:
            if self.wait is None:
                send(-1, "reply")
            else:
                assert self.replies < 2
                if self.replies == 0:
                    port["scout"] = 0
                else:
                    port["fast"] = True
                self.replies += 1
                log("reply", self.replies)
        if "scout" in port and "fast" in port:
            assert not self.mirror
            self.mirror = True
            log("mirror")
        elif "scout" in port:
            k = port["scout"]
            send(int(k == 0), "scout", (k+1) % 5)
        elif "fast" in port:
            send(1, "fast")

        if "back" in port:
            if self.wait is None:
                send(-1, "back")
            elif self.left:
                self.left -= 1
                send(1, "out", self.left == 0)
            else:
                assert self.replies == 2
                self.front, self.wait = self.wait, None
                self.replies = 0
                log("done")
        if "slow" in port:
            k, erase = port["slow"]
            if self.mirror:
                self.mirror = not erase
                log("turn")
                send(-1, "back")
            else:
                send(int(k == 14), "slow", ((k+1) % 15, erase))
        if "out" in port:
            if self.mirror:
                self.mirror = not port["out"]
                send(-1, "back")
            else:
                send(1, "out", port["out"])

        if "stop" in port:
            if outlet:
                log("outlet")
                port["line"] = True
            else:
                send(-1, "stop")
        if "line" in port:
            if detector:
                log("detector")
            else:
                send(1, "line")


class Mesh:
    def __init__(self, rules, marks):
        self.rules = tuple(2*(body(binary(w))-4) if w else None for w in rules)
        if not self.rules or 1 not in marks:
            raise ValueError("need a nonempty table and the initial station")
        self.cells = {d: Cell(known=True) for d in marks}
        self.cells[1].front = 0
        self.cells[1].boot = True
        self.inbox = {}

    def tick(self, row, start, receiver):
        """Routing harness. Cell.update gets only its own raw sample."""
        inbox, self.inbox = self.inbox, {}
        if start:
            inbox.setdefault(0, {})["scan"] = ("free", 0)
        events = []
        for d, ports in inbox.items():
            def send(delta, name, value=True):
                assert -1 <= delta <= 1 and d+delta >= 0
                slot = self.inbox.setdefault(d+delta, {})
                assert name not in slot
                slot[name] = value

            def log(name, value=None):
                events.append((name, d, value))

            if d not in self.cells:
                self.cells[d] = Cell()
            raw = row[d] == "1" if "scan" in ports else None
            self.cells[d].update(self.rules, raw, ports, d == 0, d == receiver, send, log)
        return events


class Report(NamedTuple):
    backend: str
    heads: list
    completions: list
    mirrors: list
    launch: tuple | None
    stop: int | None


def replay(tape, rules, until, backend="auto", width=64):
    if until < 0 or width < 2:
        raise ValueError("invalid horizon or width")
    installed = prepare(tape, backend)
    tip = installed.start+len(installed.data)-1
    initial = prime(len(tape), backend)
    age = body(tape)+1
    while True:
        windows = [(t, tip+t+1-width, width) for t in range(until+1)]
        engine, data = sample(installed, windows, backend)
        rows = [w[::-1] for w in data]
        mesh = Mesh(rules, initial)
        current = tape
        heads, completed, mirrors = [], [], []
        launch = stop = None
        for micro in range(2*until+1):
            t, odd = divmod(micro, 2)
            if any(d >= width and "scan" in ports for d, ports in mesh.inbox.items()):
                width *= 2
                break
            events = mesh.tick(rows[t], not odd, tip+t if not odd else None)
            for name, d, value in events:
                if name == "head":
                    k = len(heads)
                    assert value == int(current[0])
                    a = ((body(current)+2) << (3*k))-age
                    assert micro == 2*a+d
                    heads.append((micro, d, value))
                    current = current[1:]+(rules[k % len(rules)] if value else "")
                elif name == "done":
                    k = len(completed)
                    expect = ((body(current)+1) << (3*(k+1)))-age
                    assert micro == 2*expect+d
                    completed.append((micro, d))
                elif name == "write":
                    origin = d
                    span = 1 << (3*(len(heads)+len(current)-len(rules[(len(heads)-1) % len(rules)])))
                elif name == "mirror":
                    assert d == origin+span//2
                    mirrors.append((micro, d))
                elif name == "launch":
                    assert not current and launch is None
                    launch = (micro, d)
                elif name == "detector":
                    assert not odd and launch and t == sum(launch)+tip and stop is None
                    stop = t
        else:
            return Report(engine, heads, completed, mirrors, launch, stop)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend))
