"""Read and time every arbitrary Queue command with a single lane.

The lane uses the ordinary two-cell Scout probe. A walker recovers
the lag on an append. No second lane follows a separate timer.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import islice

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.forward.local.forward_local import decode, serial
from research.forward.scout.forward_scout import Lane, Probe, PAIRS
from research.forward.duet.forward_tandem import Cursor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def discount(late, bit):
    return (116 if late else 132)+2*bit


@dataclass(frozen=True)
class Event:
    slot: int
    value: int | None
    start: int
    seen: int
    finish: int
    lag: int
    seen_lag: int

    def reports(self, mark=None):
        if mark is None:
            return self.value is None
        return self.value == 1 and self.slot == mark


@dataclass(frozen=True)
class Pulse:
    bit: int
    begin: int
    end: int
    lag: int
    end_lag: int
    home: int


class Run:
    def __init__(self, row, size, d):
        self.strip = Cursor(row, d)
        self.table = serial(self.strip, size)
        self.scouts = []
        self.probe = Probe(Lane(self.strip, self.scouts))
        self.slot = 0
        self.x = self.remainder = 0
        self.pending = []
        self.late = False
        self.mode = "main"
        self.second = False
        self.events = []
        self.pulses = []
        self.pairs = bytearray()
        self.start, self.lag = self.strip.tick, 0

    def close(self, cap):
        self.events.append(Event(self.slot, self.value, self.start, self.seen,
                                 self.strip.tick, self.lag, self.seen_lag))
        if self.value is None or len(self.events) == cap:
            return True
        self.slot = (self.slot+1) % len(self.table)
        self.start = self.strip.tick
        self.lag = self.probe.h
        self.mode = "main"
        return False

    def arrived(self, cap):
        """Only home tests on the final leg can restart the pair."""
        self.pulses.append(Pulse(self.pending[0], self.begin, self.end,
                                 self.begin_lag, self.end_lag, self.strip.tick))
        self.late = True
        self.probe.arm()
        self.probe.lane.ray = -3
        self.pending = self.pending[1:]
        if self.pending:
            self.mode = "inspect"
            return False
        return self.close(cap)

    def signal(self, raw, cap):
        phase = self.probe.signal(raw)
        if phase is None:
            return False
        self.probe.arm()
        if self.mode == "pulse":
            self.end = self.strip.tick
            self.end_lag = self.probe.h
            self.mode = "return"
            return False
        v = decode(self.second, phase)
        self.second = v == "second"
        if self.second:
            return False
        if self.mode == "inspect":
            if v is None:
                self.begin = self.strip.tick
                self.begin_lag = self.probe.h
                self.mode = "pulse"
            return False
        self.value = v
        self.seen, self.seen_lag = self.strip.tick, self.probe.h
        self.pending = self.table[self.slot] if v == 1 else []
        if self.pending:
            self.mode = "inspect"
            return False
        return self.close(cap)

    def walk(self, west):
        if west:
            speed = 8
        elif self.mode == "main":
            speed = 0
        elif self.mode == "pulse":
            speed = 8-discount(self.late, self.pending[0])
        else:
            speed = 8
        dx, self.remainder = divmod(self.remainder+speed, 128)
        self.x += dx


def observe(row, size, d, cap):
    if cap < 1 or d < 1 or size < 1 or d % size:
        raise ValueError("Invalid replay length or header dimensions")
    run = Run(row, size, d)
    lane = run.probe.lane
    s = run.strip
    while True:
        restart = run.mode == "return" and run.x == run.remainder == 0
        if restart and run.arrived(cap):
            return run
        raw = 16 if run.mode == "return" else lane.read()
        if raw != 16 and run.signal(raw, cap):
            run.pairs.append(raw | (restart << 3))
            return run
        west = run.mode != "return" and run.probe.move(raw)
        run.walk(west)
        run.pairs.append(raw | (west << 2) | (restart << 3))
        s.tick += 1
        s.bits ^= (s.bits >> 1) | (s.bits >> 2)


def validate(program, word, run):
    """After the run only. Compare dates to the source and all return legs."""
    if run.table != [list(map(int, rule)) for rule in program.rules]:
        raise AssertionError("Incorrect serial header")
    p, initial = run.strip.p, launch(0, word)

    def stamp(n, w, late):
        return p*(16*late*8**(n+len(w))+launch(3*n, w)+8**n-initial)

    late, lag = False, 0
    pulses = iter(run.pulses)
    states = program.states(word, len(run.events))
    for j, event in enumerate(run.events):
        slot, tape = next(states)
        bit = int(tape[0]) if tape else None
        output = program.rules[slot] if bit == 1 else ""
        start = stamp(j, tape, late)+lag
        w = tape[1:]
        if tape:
            seen = stamp(j+1, w, late)+event.seen_lag
        else:
            seen = p*((16*late+8)*8**j-initial)+event.seen_lag
        finish = seen
        if event.seen_lag < lag:
            raise AssertionError(("lag", event))
        for b in output:
            q = 8**(j+1+len(w))
            pulse = next(pulses)
            begin = p*((16*late+8)*q-initial)+pulse.lag
            end = p*((16*late+16)*q-initial)+pulse.end_lag
            w += b
            late = True
            finish = stamp(j+1, w, late)
            if (pulse.end_lag < pulse.lag or end >= finish or
                    pulse != Pulse(int(b), begin, end, pulse.lag, pulse.end_lag, finish)):
                raise AssertionError(("pulse", pulse))
        expected = Event(slot, bit, start, seen, finish, lag, event.seen_lag)
        if event != expected:
            raise AssertionError(("event", event, expected))
        lag = 0 if output else event.seen_lag
    if next(pulses, None) is not None:
        raise AssertionError("Trailing pulse")
    if 128*run.x+run.remainder != 8*lag:
        raise AssertionError("Walker out of step")


def samples(run):
    yield from run.strip.samples
    ray = -3
    for t, v in enumerate(run.pairs, run.strip.p):
        if v & 8:
            ray = -3
        if not v & 16:
            yield t, t+ray, PAIRS[v & 3]
        if v & 4:
            ray -= 2


def verify(program, word, run, backend="auto"):
    """Independently replay every adjacent pair on the original orbit."""
    validate(program, word, run)
    for windows in (samples(run), iter(run.scouts)):
        while batch := list(islice(windows, 131072)):
            name, data = sample(run.strip.row, ((t, i, 2) for t, i, _ in batch), backend)
            for window, bits in zip(batch, data, strict=True):
                if window[2] != bits:
                    raise AssertionError(("sample", window, bits))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=3)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(p.rules):
        parser.error("Mark outside program")
    run = observe(encode(p, args.word, args.backend), len(p.rules), len(header(p)), args.events)
    validate(p, args.word, run)
    for e in run.events:
        print(e)
    print("pulses", run.pulses)
    print("pair samples", sum(1 for _ in samples(run))+len(run.scouts),
          "reported", any(e.reports(args.mark) for e in run.events))
    if args.verify:
        print("direct replay", verify(p, args.word, run, args.backend))


if __name__ == "__main__":
    main()
