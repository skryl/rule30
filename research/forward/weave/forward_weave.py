"""Cyclic tag trits on Rule 30's westbound Queue collisions.

The only alarm condition is an auxiliary live end flag on a raw zero.
There is no alteration of a Rule 30 cell. The pulse messages and the
finite, sparse relay states are external to the binary rule.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import evolve
from research.forward.wave import forward_wave as wave
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


def pack(word):
    return "0"*(len(word)+1)+"1"+binary(word)


def digit(word, n):
    """Indexed from zero. In a relay this reads only a fixed appendant."""
    i = ((n+1) & -(n+1)).bit_length()-1
    return int(word[i]) if i < len(word) else None


@dataclass(frozen=True)
class Broad:
    shade: bool
    digit: int | None


@dataclass(frozen=True)
class Live:
    phase: int
    digit: int | None


class Relay:
    """One finite controller per historical collision.

    Visit uses only the physical termination flag and incoming message.
    A logical time, address, interval size or tap number is never supplied.
    """

    def __init__(self, program):
        self.rules = program.rules
        self.mode = "idle"
        self.counter = 0
        self.wait = 0

    def start(self, command, incoming):
        self.mode, self.pending = command
        if self.mode == "first":
            self.wait = 5
        if self.mode == "data":
            self.last = incoming
        return self.mode

    def send(self, msg):
        if self.wait:
            self.wait -= 1
            if not self.wait:
                msg.command = ("prep", None)

    def prelude(self, msg):
        if self.mode == "first":
            self.counter = (self.counter+1) % 1024
            msg.payload = bool(self.counter & 512)
            self.send(msg)
            return
        if self.mode == "prep":
            if msg.tint == 0:
                self.mode = "delimiter"
                msg.command = ("data", None)
            elif msg.tint == 1:
                self.mode = "divide"
                self.wait = 5
            else:
                raise AssertionError("bad preamble")
        if self.mode == "divide":
            if msg.payload != (self.counter & 1):
                self.counter = (self.counter+1) % 128
            msg.payload = bool(self.counter & 64)
            self.send(msg)
        else:
            msg.payload = Broad(msg.payload, None)

    def prepare(self, msg):
        if self.mode == "data":
            if msg.tint == 2:
                self.mode = "terminal"
            else:
                self.mode = "field"
                self.wait = 1 if not msg.tint else 5
                self.forward = 1-msg.tint
        if self.mode == "terminal":
            self.counter = (self.counter+1) % 4
            msg.payload = Live(0, msg.payload.digit) if self.counter == 1 else None
            return
        fresh = msg.payload
        if self.wait:
            self.wait -= 1
            if not self.wait:
                msg.command = ("data", self.forward)
        if fresh.shade != self.last.shade and self.last.digit is None:
            self.counter ^= 1
        self.last = fresh
        if fresh.digit is None and not self.counter:
            msg.payload = Broad(fresh.shade, self.pending)

    def continue_pulse(self, msg):
        value = msg.payload.digit
        if value is None and self.head == 1:
            word = self.rules[self.slot]
            value = digit(word, self.counter)
            self.counter = (self.counter+1) % (1 << len(word))
        following = (self.slot+int(self.head is not None)) % len(self.rules)
        msg.payload = Live(following, value)

    def visit(self, hit, msg):
        if self.mode == "idle":
            if hit and msg.command is not None:
                return self.start(msg.command, msg.payload)
            if hit and isinstance(msg.payload, Live):
                self.mode = "live"
                self.slot = msg.payload.phase
                self.head = msg.payload.digit
                return "open"
        elif self.mode == "live":
            if not hit:
                self.continue_pulse(msg)
        elif self.mode in ("first", "prep", "divide", "delimiter"):
            self.prelude(msg)
        else:
            self.prepare(msg)
        return None


@dataclass(frozen=True)
class Test:
    tick: int
    ray: int
    tag: Live
    bit: int

    @property
    def fires(self):
        return self.tag.digit is None and self.bit == 0


class Trial(wave.Trial):
    initial = ("first", None)

    def __init__(self, row, program, limit):
        if limit < 1:
            raise ValueError("need a positive replay length")
        super().__init__(row, header(program))
        self.limit = limit
        self.relay = lambda: Relay(program)
        self.delayed = []
        self.opens = []
        self.tests = []
        self.alarms = []

    def log(self, event):
        self.events.append(event)
        if event.action == "open":
            self.opens.append(event)

    def check(self, ray, label):
        test = Test(self.tick, ray, label, self.bit(ray))
        self.tests.append(test)
        if test.fires:
            self.alarms.append(test)

    def process(self, ray, msg, release):
        if isinstance(msg.payload, Live):
            if ray & 1:
                self.delayed.append((ray, msg.payload))
            else:
                self.check(ray, msg.payload)
        return super().process(ray, msg, release)

    def step(self):
        super().step()
        for ray, label in self.delayed:
            self.check(ray, label)
        self.delayed.clear()
        # The command cap only bounds the numerical experiment.
        self.finished = bool(self.alarms) or len(self.opens) >= self.limit

    def play(self, single=False):
        """Optionally batch intervals without any pulse or pending check.

        The exact return of the trigger suffix and shift register lets
        the simulator replay its last pattern until the next match.
        All binary row updates are performed in both modes.
        """
        while not self.finished:
            if single or self.active or self.unused:
                self.step()
                continue
            elapsed = self.tick-self.emissions[-1]
            p = self.sender.period
            if not 0 < elapsed < p:
                raise AssertionError("invalid source gap")
            self.eyes.extend(self.eyes[-p:-elapsed])
            self.bits = evolve(self.bits, p-elapsed)
            self.tick += p-elapsed
            self.eye.history = self.eye.target
            self.emissions.append(self.tick)
            self.active[self.sender.rail] = wave.Message(), self.tick
        return self


def observe(program, word, limit, backend="auto", single=False):
    row = encode(program, pack(word), backend)
    return Trial(row, program, limit).play(single)


def validate(program, word, trial):
    """Independently check every live site and its tag after execution."""
    start = launch(0, pack(word))
    top = 3*len(pack(word))+4
    base = 1 << top
    sender = trial.sender
    h = (-sender.rail-2)//2
    if trial.emissions != list(range(sender.period+h, trial.tick+1, sender.period)):
        raise AssertionError("trigger word")
    terminal, = [ray for ray, r in trial.cells.items() if r.mode == "terminal"]
    if len(trial.cells) > (start+len(trial.emissions)).bit_length():
        raise AssertionError("relay count")
    tapes = [word]
    for i, e in enumerate(trial.opens):
        tape = tapes[-1]
        expected = (base*(1 << i)-start)*sender.period+(-2-e.ray)//2
        if expected != e.tick:
            raise AssertionError(("command tick", expected, e))
        if not tape:
            if i+1 != len(trial.opens):
                raise AssertionError("commands after halt")
            break
        rule = program.rules[i % len(program.rules)]
        tapes.append(tape[1:]+(rule if tape[0] == "1" else ""))
    if not trial.opens or (len(trial.opens) < trial.limit and not trial.alarms):
        raise AssertionError("missing commands")
    checks = []
    for age in range(1, (1 << (len(trial.opens)-1))+1):
        end = (age & -age).bit_length()-1
        rank = 0
        for ray in range(terminal-1, trial.opens[end].ray-1, -1):
            if ray < trial.opens[rank].ray:
                rank += 1
            tag = Live(rank % len(program.rules), digit(tapes[rank], (age >> rank)-1))
            tick = (base*age-start)*sender.period+(-1-ray)//2
            bit = int(ray != trial.opens[end].ray)
            checks.append(Test(tick, ray, tag, bit))
    if sorted(checks, key=lambda t: (t.tick, t.ray)) != sorted(
            trial.tests, key=lambda t: (t.tick, t.ray)):
        raise AssertionError(("live field", checks[:30], trial.tests[:30]))
    if [e for e in checks if e.fires] != trial.alarms:
        raise AssertionError("local signal")
    if bool(trial.alarms) != ("" in tapes[:len(trial.opens)]):
        raise AssertionError("halt status")

def verify(trial, backend="auto"):
    """Independent Rule 30 replay, including the delayed write cells."""
    name, count = wave.verify(trial, backend)
    expected = sorted((t.tick, t.tick+t.ray, str(t.bit)) for t in trial.tests)
    _, raw = sample(trial.row, [(t, i, 1) for t, i, _ in expected], backend)
    if raw != [value for _, _, value in expected]:
        raise AssertionError("physical write")
    return name, count, len(expected)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--commands", type=int, default=3)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--single", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.commands < 1:
        parser.error("positive replay length required")
    p = Program(tuple(args.rules.split(",")))
    run = observe(p, args.word, args.commands, args.backend, args.single)
    validate(p, args.word, run)
    print("Queue patch", pack(args.word))
    for e in run.opens:
        state = run.cells[e.ray]
        print("open", e.tick, "ray", e.ray, "slot", state.slot, "head", state.head)
    print(len(run.collisions), "collisions,", len(run.cells), "relays")
    for a in run.tests:
        print("test", a.tick, a.ray, a.tag, "bit", a.bit, "alarm", a.fires)
    if args.verify:
        backend, n, t = verify(run, args.backend)
        print(backend, "checked", n, "strip cells,", t, "live cells and the trigger")


if __name__ == "__main__":
    main()
