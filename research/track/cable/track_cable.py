"""One-way pair sweeps and a stationary external two-bit receiver."""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.track.needle.track_needle import prepare
from research.track.station.track_station import body, prime


class Packet(NamedTuple):
    high: bool
    fresh: bool


class Sender:
    """Known flags move east. Sweeps and finished packets move west.

    The default simulator skips inert copies along straight wire segments.
    Literal mode executes each individual westward hop.
    """

    def __init__(self, marked, literal=False):
        self.known = set(marked)
        self.live = {}
        self.flight = {}
        self.literal = literal

    def tick(self, generation, tip, raw):
        if self.literal:
            self.flight = {x-1: p for x, p in self.flight.items()}
        self.live[0] = 0
        following = {}
        for d, phase in self.live.items():
            for i in (d, d+1):
                if raw[i] == "0":
                    p = Packet(phase == 0, i not in self.known)
                    self.known.add(i)
                    site = tip-d
                    assert site >= 1
                    address = site if self.literal else generation+site
                    assert address not in self.flight
                    self.flight[address] = p
                    break
                if i in self.known:
                    phase = (phase+1) % 3
            else:
                following[d+2] = phase
        self.live = following
        return self.flight.pop(0 if self.literal else generation, None)


@dataclass(slots=True)
class Cell:
    state: str = "empty"
    phase: int = 0
    count: int = 0
    replies: int = 0
    left: int = 0
    mirror: bool = False

    def tick(self, rules, port, outlet, send, log):
        """No coordinates, command numbers, logical or physical times."""
        packet = port.get("packet")
        if "begin" in port:
            assert packet is None and self.state == "empty"
            packet, self.phase, action = port["begin"]
            if action is None:
                log("done")
                if packet.fresh:
                    log("start")
                    send(-1, "stop")
                    self.state = "finished"
                else:
                    self.state = "listen"
            else:
                self.state = "wait"
                self.left = action
                port["slow"] = (0, self.left == 0)
                log("write")
        elif packet is not None:
            if self.state == "boot":
                self.state = "listen"
            elif self.state == "divide":
                self.count = (self.count+1) % 8
                if not self.count:
                    send(1, "packet", packet)
            elif self.state in ("listen", "second", "third"):
                if self.state == "listen":
                    log("head", int(packet.high))
                if self.state == "third" or (self.state == "listen" and packet.high):
                    action = rules[self.phase] if self.state == "listen" else None
                    send(1, "begin", (packet, (self.phase+1) % len(rules), action))
                    self.state = "divide"
                    self.count = 0
                elif self.state == "listen":
                    self.state = "second"
                else:
                    self.state = "third"
        if self.state == "wait" and packet and packet.fresh and self.replies < 2:
            if self.replies:
                port["fast"] = True
            else:
                port["scout"] = 0
            self.replies += 1

        if "scout" in port and "fast" in port:
            assert not self.mirror
            self.mirror = True
            log("mirror")
        elif "scout" in port:
            f = port["scout"]
            send(1-f, "scout", 1-f)
        elif "fast" in port:
            send(1, "fast")
        if "slow" in port:
            f, erase = port["slow"]
            if self.mirror:
                self.mirror = not erase
                send(-1, "back")
            else:
                send(int(f == 2), "slow", ((f+1) % 3, erase))
        if "out" in port:
            if self.mirror:
                self.mirror = not port["out"]
                send(-1, "back")
            else:
                send(1, "out", port["out"])
        if "back" in port:
            if self.state != "wait":
                send(-1, "back")
            elif self.left:
                self.left -= 1
                send(1, "out", self.left == 0)
            else:
                assert self.replies == 2
                log("done")
                self.state = "listen"
        if "stop" in port:
            if outlet:
                log("output")
            else:
                send(-1, "stop")


class Receiver:
    def __init__(self, rules):
        self.rules = tuple(body(binary(w))//2-2 if w else None for w in rules)
        if not self.rules:
            raise ValueError("empty rule table")
        self.cells = {0: Cell("boot")}
        self.next = {}

    def tick(self, packet):
        now, self.next = self.next, {}
        if packet is not None:
            now.setdefault(0, {})["packet"] = packet
        events = []
        for d, ports in now.items():
            def send(delta, name, value=True):
                assert -1 <= delta <= 1 and d+delta >= 0
                slot = self.next.setdefault(d+delta, {})
                assert name not in slot
                slot[name] = value

            def log(name, value=None):
                events.append((name, d, value))

            if d not in self.cells:
                self.cells[d] = Cell()
            self.cells[d].tick(self.rules, ports, d == 0, send, log)
        return events


class Report(NamedTuple):
    backend: str
    heads: list
    completions: list
    mirrors: list
    launch: tuple | None
    stop: int | None


def replay(tape, rules, until, backend="auto", width=64, literal=False):
    """Physical timestamps only. The separate direct execution is a check."""
    if width < 2 or until < 0:
        raise ValueError("invalid horizon or width")
    age = body(tape)+1
    origin = age+1
    row = Row(prepare(tape, backend).data, -age)
    marks = prime(len(tape), backend)
    while True:
        windows = [(g, origin+g+1-width, width) for g in range(until+1)]
        engine, raw = sample(row, windows, backend)
        tx = Sender(marks, literal)
        rx = Receiver(rules)
        heads, completions, mirrors = [], [], []
        current = tape
        launch = stop = None
        for g, bits in enumerate(raw):
            if any(d+1 >= width for d in tx.live):
                width *= 2
                break
            packet = tx.tick(g, origin+g, bits[::-1])
            assert (packet is not None) == (g >= origin and (g-origin) % 2 == 0)
            if packet is not None:
                a = age+(g-origin)//2
                rank = (a & -a).bit_length()-1
                assert packet == Packet(rank % 3 == 0, a == 1 << rank)
            for name, k, value in rx.tick(packet):
                if name == "head":
                    assert k == len(heads) and value == int(current[0])
                    expected = ((body(current)+2) << (3*k))-age
                    assert g == origin+2*expected+k
                    heads.append((g, k, value))
                    current = current[1:]+(rules[k % len(rules)] if value else "")
                elif name == "done":
                    assert k == len(completions)+1
                    expected = ((body(current)+1) << (3*k))-age
                    assert g == origin+2*expected+k
                    completions.append((g, k))
                elif name == "mirror":
                    mirrors.append((g, k))
                elif name == "start":
                    assert not current and launch is None
                    launch = (g, k)
                elif name == "output":
                    assert stop is None and launch and sum(launch) == g
                    stop = g
        else:
            return Report(engine, heads, completions, mirrors, launch, stop)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend, literal=args.literal))
