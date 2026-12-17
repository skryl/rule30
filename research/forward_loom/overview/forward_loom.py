"""One binary choice per westbound Rule 30 contact, never rewritten.

Three auxiliary wires follow the physical 01 fronts. The program reads
one delayed data pulse and fixes its appender. The raw zero identifies
the receiving site of an armed handoff. This is an augmented observer.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import evolve
from research.forward.wave import forward_wave as wave
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Wires:
    data: bool = False
    rear: bool = False
    probe: bool = False


class Gates:
    """Transient shift gates, one tick per letter and one for a step.

    A given installation is cleared once both trailing pulses have
    left. An idle input is indistinguishable from three zero wires.
    """

    def __init__(self, addition="", advance=False, block=False, accept=False):
        self.addition = addition
        self.advance = advance
        self.block = block
        self.accept = accept
        self.bits = [False] * len(addition)
        self.prev = self.sent_rear = self.sent_probe = False

    def clock(self, wires):
        d, t, q = wires.data, wires.rear, wires.probe
        for i, b in enumerate(self.addition):
            d |= t and b == "1"
            self.bits[i], t = t, self.bits[i]
        if self.advance:
            self.prev, q = q, self.prev
        self.sent_rear |= t
        self.sent_probe |= q
        return None if self.block else Wires(d, t, q)

    @property
    def done(self):
        return self.sent_rear and self.sent_probe


@dataclass(frozen=True)
class Scan:
    previous: int | None


@dataclass(frozen=True)
class Activate:
    armed: bool


class Relay:
    """Persistent state at a reached tap. No date or address inputs."""

    def __init__(self):
        self.mode = "idle"
        self.pending = False
        self.b = None

    def sample(self, wires, empty_mode):
        if self.b is not None or not wires.probe:
            raise AssertionError("duplicate or unstrobbed sample")
        self.b = wires.data
        if empty_mode:
            self.empty = wires.rear

    def front(self, hit, msg, rules, mark):
        if hit:
            if self.mode == "input" and self.wait:
                self.wait -= 1
                if not self.wait:
                    raise AssertionError("activation lost on a collision")
            write = msg.command is not None
            if write:
                if self.mode != "idle":
                    raise AssertionError("repeated activation")
                if isinstance(msg.command, Scan):
                    self.mode = "learning"
                    self.previous = msg.command.previous
                else:
                    self.mode = "active"
                self.pending = True
            return Gates(block=True, accept=write)
        if self.mode == "idle":
            return None
        if self.b is None:
            raise AssertionError("probe has not arrived")
        if self.mode == "learning":
            if msg.tint == 2:
                self.mode = "terminal"
            else:
                self.mode = "input"
                self.read = 1-msg.tint
                self.wait = 1 if self.read else 5
        if self.mode == "input":
            if self.wait:
                self.wait -= 1
                if not self.wait:
                    msg.command = Scan(self.read)
                    self.pending = False
            return Gates("" if self.previous is None else str(self.previous))
        if self.mode == "terminal":
            msg.payload = 0
        if self.pending:
            armed = self.empty if mark is None else self.b and msg.payload == mark
            msg.command = Activate(armed)
            self.pending = False
        word = rules[msg.payload] if self.b else ""
        msg.payload = (msg.payload+1) % len(rules)
        return Gates(word, advance=True)


@dataclass(frozen=True)
class Probe:
    tick: int
    ray: int
    bit: bool
    rear: bool


@dataclass(frozen=True)
class Hand:
    tick: int
    ray: int
    phase: int
    armed: bool


@dataclass(frozen=True)
class Test:
    tick: int
    ray: int
    armed: bool
    raw: int

    @property
    def fires(self):
        return self.armed and not self.raw


class Trial(wave.Trial):
    """One step per real tick. Coordinates and logs are for replay only.

    A message has a primary carrier and three delay-gate fields. Gates
    remain local to their east-moving rays until the two timing pulses
    have passed. The native backend checks the physical routing samples.
    """

    def __init__(self, row, program, limit, mark):
        if limit < 1 or (mark is not None and not 0 <= mark < len(program.rules)):
            raise ValueError("positive replay length and valid optional mark required")
        super().__init__(row, header(program))
        self.limit = limit
        self.rules = program.rules
        self.mark = mark
        self.probes, self.hands, self.tests, self.delayed = {}, [], [], []
        self.gates, self.wires = {}, {}
        self.visits = self.landings = 0

    def primary(self, ray, msg, release):
        hit = self.bit(ray) == (ray & 1)
        if isinstance(msg.command, Activate):
            if ray & 1:
                self.delayed.append((ray, msg.command.armed))
            else:
                self.tests.append(Test(self.tick, ray, msg.command.armed, self.bit(ray)))
            if hit:
                self.landings += 1
        old = ray in self.cells
        if hit:
            self.collisions.append((release, ray, self.tick))
            if not old:
                self.cells[ray] = Relay()
        if old or hit:
            before, phase = msg.command, msg.payload
            relay = self.cells[ray]
            gates = relay.front(hit, msg, self.rules, self.mark)
            if gates:
                self.gates[ray] = gates
            if not hit and before is None and isinstance(msg.command, Activate):
                self.hands.append(Hand(self.tick, ray, phase or 0, msg.command.armed))
            if old:
                msg.tint = (msg.tint+1) % 3
        return hit

    def transfer(self, ray, packets, signals):
        self.visits += 1
        if ray in self.active:
            if ray in self.gates:
                raise AssertionError("overlapping service")
            msg, release = self.active[ray]
            if not self.primary(ray, msg, release):
                packets[ray-1] = msg, release
        incoming = self.wires.get(ray, Wires())
        gate = self.gates.get(ray)
        if gate:
            if gate.accept and incoming.probe:
                self.cells[ray].sample(incoming, self.mark is None)
                self.probes[ray] = Probe(self.tick, ray, incoming.data, incoming.rear)
            outgoing = gate.clock(incoming)
            if gate.done:
                del self.gates[ray]
        else:
            outgoing = incoming
        if outgoing is not None:
            signals[ray-1] = outgoing

    def trigger(self):
        self.emissions.append(self.tick)
        key = self.sender.rail
        if key in self.wires or key in self.active:
            raise AssertionError("occupied source")
        self.active[key] = wave.Message(Scan(None) if self.unused else None), self.tick
        self.wires[key] = Wires(rear=True, probe=True)
        self.unused = False

    def step(self):
        # The two sites of the 01 strip are processed in one local step.
        for r in self.wires.keys() | self.gates.keys():
            if not r & 1:
                self.transfer(r, self.active, self.wires)
        active, wires = {}, {}
        for r in self.wires.keys() | self.gates.keys():
            if r & 1:
                self.transfer(r, active, wires)
        self.active, self.wires = active, wires
        bit = self.bit(self.sender.eye)
        self.eyes.append(bit)
        self.bits ^= (self.bits >> 1) | (self.bits >> 2)
        self.tick += 1
        if self.eye.feed(bit):
            self.trigger()
        for r, armed in self.delayed:
            self.tests.append(Test(self.tick, r, armed, self.bit(r)))
        self.delayed.clear()
        self.finished = self.landings >= self.limit

    def play(self, single=False):
        while not self.finished:
            if single or self.wires or self.gates or self.unused:
                self.step()
                continue
            # Only intervals with no pending pulses. As in Weave, the
            # native replay verifies the exact return of the trigger.
            elapsed = self.tick-self.emissions[-1]
            p = self.sender.period
            if not 0 < elapsed < p:
                raise AssertionError("source gap")
            self.eyes.extend(self.eyes[-p:-elapsed])
            self.bits = evolve(self.bits, p-elapsed)
            self.tick += p-elapsed
            self.eye.history = self.eye.target
            self.trigger()
        return self


def observe(program, word, limit, mark=None, backend="auto", single=False):
    return Trial(encode(program, word, backend), program, limit, mark).play(single)


def validate(program, word, trial):
    """Compare the complete pulse log with an ordinary cyclic tag tape.

    The ages, ranks and logical states in this check do not participate
    in discovering, routing or interpreting the physical pulses.
    """
    start = launch(0, word)
    p = trial.sender.period
    h = (-trial.sender.rail-2)//2
    if trial.emissions != list(range(p+h, trial.tick+1, p)):
        raise AssertionError("trigger word")
    if len(trial.cells) > (start+len(trial.emissions)).bit_length():
        raise AssertionError("relay count")
    if len(trial.hands) != trial.limit:
        raise AssertionError("wrong number of handoffs")
    terminal, = [r for r, obj in trial.cells.items() if obj.mode == "terminal"]
    collisions = {release: ray for release, ray, _ in trial.collisions}
    rank = 3*len(word)+4
    age = 12*8**len(word)
    ray = terminal
    tape = word
    ended = False
    tests = []
    for n, hand in enumerate(trial.hands):
        choice = trial.probes[ray]
        bit = tape.startswith("1")
        rear = not tape and not ended
        previous = (age-start)*p
        if collisions[previous+h] != ray:
            raise AssertionError("wrong activation")
        if choice != Probe(previous+(-2-ray)//2+n, ray, bit, rear):
            raise AssertionError(("sample", choice, n, tape))
        phase = n % len(program.rules)
        armed = rear if trial.mark is None else bit and phase == trial.mark
        age = 1 << (rank+n)
        stamp = (age-start)*p
        if hand != Hand(stamp+(-2-ray)//2, ray, phase, armed):
            raise AssertionError(("handoff", hand, n, tape))
        target = collisions[stamp+h]
        for r in range(ray-1, target-1, -1):
            tests.append(Test(stamp+(-1-r)//2, r, armed, int(r != target)))
        ray = target
        if tape:
            tape = tape[1:]+(program.rules[phase] if bit else "")
        else:
            ended = True
    if trial.tests != tests:
        raise AssertionError(("activation path", trial.tests, tests))


def verify(trial, backend="auto"):
    """Native raw-cell checks for every carrier and every activation."""
    name, count = wave.verify(trial, backend)
    tests = [(x.tick, x.tick+x.ray, 1) for x in trial.tests]
    _, rows = sample(trial.row, tests, backend)
    if rows != [str(x.raw) for x in trial.tests]:
        raise AssertionError("activation write")
    return name, count, len(tests)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--commands", type=int, default=4)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--single", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    result = observe(p, args.word, args.commands, args.mark, args.backend, args.single)
    validate(p, args.word, result)
    for n, hand in enumerate(result.hands):
        x = result.probes[hand.ray]
        print("pop", n, "slot", hand.phase, "ray", hand.ray, "sample", x.tick,
              "bit", int(x.bit), "empty", int(x.rear), "send", hand.tick)
    for test in result.tests:
        if not test.raw:
            print("collision", test.tick, "ray", test.ray, "signal", test.fires)
    print(len(result.collisions), "physical collisions,", len(result.cells),
          "visited rays,", result.visits, "wire samples")
    if args.verify:
        backend, n, t = verify(result, args.backend)
        print(backend, "checked", n, "strip cells,", t, "activation cells and the trigger")


if __name__ == "__main__":
    main()
