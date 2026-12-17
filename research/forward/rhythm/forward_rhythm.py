"""Two adjacent-pair sensors and four origin walkers for Queue.

The controller branches on pair readings and origin flags alone.
It never asks for an elapsed time, a distance or an old row.
The replay log also checks the alternative halt by coincidence.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board
from research.forward.local.forward_local import serial
from research.forward.duet.forward_tandem import Cursor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def select(pair):
    if pair == 2:  # 01 in spatial order
        return None
    return 1 if pair == 3 else 2


def literal(raw, side):
    return int(bool(raw & side))


class Clock:
    """Finite choice of which walker is active in each pair."""
    def __init__(self, lead, spare):
        self.lead, self.spare = lead, spare

    def exchange(self):
        self.lead, self.spare = self.spare, self.lead

    def speeds(self, rates, incoming, outgoing):
        rates[self.lead] = -incoming
        rates[self.spare] = outgoing


class Control:
    """Only fixed-length state and the finite table are kept here.

    Sense asks for the current adjacent pair on the given lane.
    Log emits diagnostics with no information flow back to control.
    """

    def __init__(self, table):
        self.table = table
        self.slot = 0
        self.front = Clock(0, 3)
        self.rear = Clock(1, 2)
        self.mode = "survey"
        self.leg = "start"
        self.pending = []
        self.route = None

    def read(self, lane, clock, home, sense, log):
        if self.leg == "start":
            log("start", lane)
            self.leg = "seek"
        if self.leg == "seek":
            raw = sense(lane)
            self.side = select(raw)
            if self.side is None:
                return False, None
            self.saved = literal(raw, self.side)
            self.leg = "long"
            log("contact", lane, self.side, self.saved)
        if not home[clock.lead]:
            return False, None
        clock.exchange()
        bit = literal(sense(lane), self.side)
        if self.leg == "long":
            log("compare", lane, bit)
            if bit == self.saved:
                self.leg = "short"
                return False, None
            value = 1
        else:
            value = 0 if bit != self.saved else None
        self.leg = "start"
        log("read", lane, bit, value)
        return True, value

    def park(self, side, log):
        self.marker = side
        self.index = -5 if self.last else -6
        self.phase = "half"
        log("park", side, self.last)

    def issue(self, sense, log):
        self.intention, self.pending = self.pending[0], self.pending[1:]
        self.before = literal(sense("rear"), self.marker)
        self.mode = "wait"
        log("write", self.before)

    def finish(self, log):
        log("command", self.slot, self.value)
        self.slot = (self.slot+1) % len(self.table)
        self.mode = "read"

    def steer(self, home, sense, log):
        if self.phase == "seek":
            side = select(sense("rear"))
            if side is not None:
                self.park(side, log)
            return
        if not home[self.rear.lead]:
            return
        self.rear.exchange()
        if self.phase == "grow":
            self.phase = "seek"
            self.last, self.route = self.route, None
            log("release", self.last)
            self.steer(home, sense, log)
            return
        self.phase = "whole"
        j = self.index
        self.index = min(75, j+1)
        for index, old, new in ((0, "wait", "rapid"), (1, "rapid", "home"),
                                (9, "wait2", "rapid2"), (10, "rapid2", "home2")):
            if j == index and self.mode == old:
                self.mode = new
                if j == 1:
                    self.intention = None
                log("turn", j)
                break
        if self.mode == "home2" and self.route is not None and j == 66+8*self.route:
            self.phase = "grow"
            log("stretch", self.route)

    def dispatch(self, home, sense, log):
        if self.mode == "survey":
            while True:
                done, value = self.read("rear", self.rear, home, sense, log)
                if not done:
                    return
                if value is None:
                    break
            self.mode = "align"
            self.last = 1
            self.park(self.side, log)
        else:
            self.steer(home, sense, log)
        if home[self.front.spare]:
            if self.mode == "align":
                self.mode = "read"
            elif self.mode == "home":
                bit = literal(sense("rear"), self.marker)
                self.route = bit ^ self.before
                self.mode = "wait2"
                log("back", bit, self.route)
            elif self.mode == "home2":
                log("return")
                if self.pending:
                    self.issue(sense, log)
                else:
                    self.finish(log)
        while self.mode == "read":
            done, value = self.read("front", self.front, home, sense, log)
            if not done:
                return
            self.value = value
            self.pending = self.table[self.slot] if value == 1 else []
            if self.pending:
                self.issue(sense, log)
            else:
                self.finish(log)

    def motion(self):
        rates = [0]*4
        west = []
        if self.mode in ("survey", "read"):
            survey = self.mode == "survey"
            clock = self.rear if survey else self.front
            if self.leg == "seek":
                west.append("rear" if survey else "front")
            elif self.leg == "long":
                clock.speeds(rates, 1, 8)
            elif self.leg == "short":
                clock.speeds(rates, 32, 32)
            if survey:
                rates[self.front.spare] = -3 if self.leg == "long" else 4
                return rates, west
        if self.phase == "seek":
            west.append("rear")
        elif self.phase == "half":
            self.rear.speeds(rates, 128, 128)
        elif self.phase == "whole":
            self.rear.speeds(rates, 64, 64)
        elif self.phase == "grow":
            self.rear.speeds(rates, 64, 512)
        if self.mode in ("wait", "home"):
            rates[self.front.spare] = 2
        if self.mode == "rapid":
            rates[self.front.spare] = -14-self.intention
        if self.mode in ("align", "wait2", "home2"):
            rates[self.front.spare] = 4
        if self.mode == "rapid2":
            rates[self.front.spare] = -414+self.route
        return rates, west


@dataclass(frozen=True)
class Event:
    tick: int
    front: int
    rear: int
    tag: str
    args: tuple


class Done(Exception):
    """The replay cap or the echo report has been reached."""


class Trial:
    """Physical environment and diagnostic logs for a controller.

    One unit of velocity is 1/512 of a physical site per tick.
    Positions are advanced in complete straight legs whenever
    no sensor is inspecting new data in the interior of a leg.
    """

    def __init__(self, row, count, d, limit):
        self.strip = Cursor(row, d)
        self.control = Control(serial(self.strip, count))
        self.events = []
        self.commands = []
        self.limit = limit
        self.rays = {"front": -3, "rear": -3}
        self.position = [8*self.strip.p, 8*self.strip.p, 0, -8*self.strip.p]
        self.speeds = set()
        self.touches = []

    def sense(self, lane):
        strip = self.strip
        ray = self.rays[lane]
        if ray < strip.bottom:
            strip._cover(ray-63)
        raw = (strip.bits >> (ray-strip.bottom)) & 3
        strip.samples.append((strip.tick, strip.tick+ray, ("00", "10", "01", "11")[raw]))
        return raw

    def log(self, tag, *args):
        e = Event(self.strip.tick, self.rays["front"], self.rays["rear"], tag, args)
        self.events.append(e)
        if tag == "contact" and args[0] == "front":
            # An optional coincidence output. It never feeds the controller.
            if e.front+(args[1] == 2) == e.rear+(self.control.marker == 2):
                self.touches.append(e.tick)
        if tag == "command":
            self.commands.append(e)
            if args[1] is None or len(self.commands) == self.limit:
                raise Done

    def advance(self, rates, west, single):
        if single or west:
            dt = 1
        else:
            # No origin flag can turn on or sensor move left between
            # now and the first integral crossing. This is a simulator
            # optimization. Every call to control still uses only flags.
            dt = min(-x//v for x, v in zip(self.position, rates)
                     if x*v < 0 and x % v == 0)
        for lane in west:
            self.rays[lane] -= 2
        for j, v in enumerate(rates):
            if abs(v) > 512:
                raise AssertionError(("velocity", v))
            self.speeds.add(v)
            self.position[j] += dt*v
        self.strip._elapse(dt)


def observe(row, count, d, limit, single=False):
    if min(count, d, limit) < 1 or d % count:
        raise ValueError("Need valid dimensions and a positive replay length")
    run = Trial(row, count, d, limit)
    while True:
        flags = tuple(x == 0 for x in run.position)
        try:
            run.control.dispatch(flags, run.sense, run.log)
        except Done:
            return run
        rates, west = run.control.motion()
        run.advance(rates, west, single)

def validate(program, word, trial):
    """Audit the entire event log after observation, including the final zero."""
    if trial.control.table != [list(map(int, w)) for w in program.rules]:
        raise AssertionError("Program header")
    events = iter(trial.events)
    count = sum(e.tag == "write" for e in trial.events)
    q = Board(0, header(program))
    k = 3*len(word)
    offsets = q.offsets(k+3*count+4)
    p = q.P
    origin = p*launch(0, word)
    raw = {(t, i-t): int(bits[::-1], 2) for t, i, bits in trial.strip.samples}
    rays = {"front": -3, "rear": -3}
    touch = []
    checks = []

    def event(tag, tick, *args):
        got = next(events, None)
        expected = Event(tick, rays["front"], rays["rear"], tag, args)
        if got != expected:
            raise AssertionError((got, expected))

    def delay(lane):
        return (-3-rays[lane])//2

    def locate(lane, stamp, rank):
        side = 1 if offsets[rank] % 2 else 2
        target = -3-2*((offsets[rank]-2)//2)
        while rays[lane] > target:
            if raw[stamp+delay(lane), rays[lane]] != 2:
                raise AssertionError(("left", stamp, lane, rays[lane]))
            rays[lane] -= 2
        tick = stamp+delay(lane)
        if rays[lane] != target or select(raw[tick, target]) != side:
            raise AssertionError(("contact", tick, lane, target, side))
        return tick, side

    def read(lane, age, unit, value, rank):
        stamp = p*age-origin
        event("start", stamp+delay(lane), lane)
        tick, side = locate(lane, stamp, rank)
        old = literal(raw[tick, rays[lane]], side)
        event("contact", tick, lane, side, old)
        first = tick+8*unit*p
        event("compare", first, lane, old ^ (value == 1))
        end = first if value == 1 else first+2*unit*p
        event("read", end, lane, old ^ (value is not None), value)
        return tick, end

    for n, b in enumerate(word+"0"):
        u = 8**n
        read("rear", launch(3*n, word[n:])+u, u, int(b), 3*n+(3 if b == "1" else 1))
    unit = 1 << k
    _, end = read("rear", 12*unit, 8*unit, None, k+2)
    marker = 1 if offsets[k+2] % 2 else 2
    event("park", end, marker, 1)
    tape = word
    final = False
    for n in range(len(trial.commands)):
        u = 8**n
        slot = n % len(program.rules)
        if final:
            contact, end = read("front", 140*unit, u, None, k+2)
            touch.append(contact)
            event("command", end, slot, None)
            if n != len(trial.commands)-1:
                raise AssertionError("Read after halt")
            break
        value = int(tape[0]) if tape else 0
        final = not tape
        age = 128*unit+launch(3*n, tape)+u
        _, end = read("front", age, u, value, 3*n+(3 if value else 1))
        tape = tape[1:]
        for b in program.rules[slot] if value else "":
            bit = int(b)
            prior = literal(raw[end, rays["rear"]], marker)
            event("write", end, prior)
            rise = 136*unit*p-origin+delay("rear")
            event("turn", rise, 0)
            event("turn", rise+8*unit*p, 1)
            mid = end+(64+4*bit)*unit*p
            event("back", mid, prior ^ bit, bit)
            if literal(raw[mid, rays["rear"]], marker) != prior ^ bit:
                raise AssertionError(("readback", mid, k))
            event("turn", rise+72*unit*p, 9)
            event("turn", rise+80*unit*p, 10)
            stamp = (672+64*bit)*unit*p-origin
            event("stretch", stamp+delay("rear")-8*unit*p, bit)
            event("release", stamp+delay("rear"), bit)
            arrival, marker = locate("rear", stamp, k+5)
            event("park", arrival, marker, bit)
            finish = end+(900+2*bit)*unit*p
            event("return", finish)
            checks.append((end, mid, -offsets[k+(2 if bit else 6)]))
            checks.append((end, finish, -offsets[k+(1 if bit else 2)]))
            tape += b
            end = finish
            unit *= 8
            k += 3
        event("command", end, slot, value)
    if next(events, None) is not None or touch != trial.touches:
        raise AssertionError(("terminal", touch, trial.touches))
    return checks

def verify(program, word, trial, backend="auto"):
    """Replay every sampled pair and check each highest changed ray."""
    checks = validate(program, word, trial)
    probes = [(t, i, 2) for t, i, _ in trial.strip.samples]
    differences = [((u, u+r, trial.strip.d+2-r), (v, v+r, trial.strip.d+2-r))
                   for u, v, r in checks]
    windows = sorted(set(probes).union(w for pair in differences for w in pair))
    name, data = sample(trial.strip.row, windows, backend)
    answers = dict(zip(windows, data, strict=True))
    for t, site, bits in trial.strip.samples:
        if answers[t, site, 2] != bits:
            raise AssertionError(("probe", t, site, bits))
    for before, after in differences:
        x, y = answers[before], answers[after]
        if x[0] == y[0] or x[1:] != y[1:]:
            raise AssertionError(("highest changed ray", before, after, x, y))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=4)
    parser.add_argument("--single", action="store_true", help="advance one physical tick at a time")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    run = observe(encode(p, args.word, args.backend), len(p.rules), len(header(p)),
                  args.events, args.single)
    checks = validate(p, args.word, run)
    for event in run.events:
        if event.tag in ("park", "write", "back", "return", "command"):
            print(event)
    print("touches", run.touches, "sampled pairs", len(run.strip.samples),
          "changes", len(checks))
    if args.verify:
        print("direct replay", verify(p, args.word, run, args.backend))


if __name__ == "__main__":
    main()
