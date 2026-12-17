"""Continuous Queue alarm on one fixed origin and the front pair.

Check the local pair each tick when the witness is physically
at site zero. The alarm has no mode, counter, clock pulse or
side selector. Two moving clocks steer the front pair.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board
from research.forward.rhythm import forward_rhythm as rhythm
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program

WITNESS = 0
PILOT = 3
MEETING = 4
INTEGER = 5


class Control(rhythm.Control):
    def __init__(self, table):
        super().__init__(table)
        self.shape = "free"

    def read(self, lane, clock, home, sense, log):
        if lane == "rear":
            return super().read(lane, clock, home, sense, log)
        if self.leg == "start":
            log("start", lane)
            self.leg = "seek"
        if self.leg == "seek":
            raw = sense(lane)
            self.side = rhythm.select(raw)
            if self.side is None:
                return False, None
            self.saved = rhythm.literal(raw, self.side)
            self.leg = "long"
            log("contact", lane, self.side, self.saved)
        if self.leg == "long":
            if not (home[MEETING] if self.shape == "free" else self.pilot_zero):
                return False, None
            self.shape = "together" if self.shape == "free" else "free"
            bit = rhythm.literal(sense(lane), self.side)
            log("compare", lane, bit)
            if bit == self.saved:
                self.leg = "short"
                return False, None
            value = 1
        else:
            if not home[WITNESS]:
                return False, None
            self.shape = "low"
            # A diagnostic run can continue past the first alarm.
            bit = rhythm.literal(sense(lane), self.side)
            value = 0 if bit != self.saved else None
        self.leg = "start"
        log("read", lane, bit, value)
        return True, value

    def dispatch(self, home, sense, log):
        if home[WITNESS]:
            raw = sense("front")
            log("origin", raw, raw != 2)
        self.pilot_zero = home[PILOT]
        flags = list(home)
        if self.shape == "together" and self.mode in ("home", "home2"):
            flags[PILOT] = home[MEETING] and home[INTEGER]
        super().dispatch(flags, sense, log)

    def motion(self):
        rates, west = super().motion()
        self.first_tick = False
        if self.mode != "read":
            return rates, west
        if self.leg == "seek":
            if self.shape == "low":
                rates[WITNESS] = 1
                self.shape = "lift"
        elif self.leg == "long":
            rates[PILOT] = 8 if self.shape == "free" else -1
            rates[WITNESS] = 8 if self.shape == "low" else 7
            if self.shape == "lift":
                self.first_tick = True
                self.shape = "low"
        elif self.leg == "short":
            rates[PILOT] = 32 if self.shape == "free" else 0
            rates[WITNESS] = -32
        return rates, west


class Trial(rhythm.Trial):
    """Controller inputs are physical flags, finite remainders and the two pairs."""
    def __init__(self, row, count, d, limit, echo):
        super().__init__(row, count, d, limit)
        self.control = Control(self.control.table)
        self.echo = echo
        self.visits = []
        self.alarms = []
        self.paths = []

    def flags(self):
        pos = self.position
        pilot = pos[PILOT]//512
        witness = (pos[WITNESS]+511)//512
        return (witness == 0, pos[1] == 0, pos[2] == 0, pos[PILOT] == 0,
                witness == pilot, pos[PILOT] % 512 == 0)

    def log(self, tag, *args):
        if tag == "origin":
            e = rhythm.Event(self.strip.tick, self.rays["front"], self.rays["rear"], tag, args)
            self.visits.append(e)
            if args[1]:
                self.alarms.append(e.tick)
                if not self.echo:
                    raise rhythm.Done
            return
        self.paths.append((tag, self.control.shape, tuple(self.position)))
        super().log(tag, *args)

    def advance(self, rates, west, single):
        # In the free catch the pilot rounds down, the witness up.
        # Their first meeting is exact. The translated write also
        # returns at exact equality. Other crossings can be skipped.
        if single or west or self.control.first_tick:
            dt = 1
        else:
            gap = self.position[WITNESS]-self.position[PILOT]
            delta = rates[WITNESS]-rates[PILOT]
            dt = min(-x//v for x, v in zip(self.position+[gap], rates+[delta])
                     if x*v < 0 and x % v == 0)
        for lane in west:
            self.rays[lane] -= 2
        for j, v in enumerate(rates):
            if abs(v) > 512:
                raise AssertionError(("velocity", v))
            self.speeds.add(v)
            self.position[j] += dt*v
        if self.position[WITNESS] < 0:
            raise AssertionError("Passed the origin")
        self.strip._elapse(dt)


def observe(row, count, d, limit, single=False, echo=False):
    if min(count, d, limit) < 1 or d % count:
        raise ValueError("Need valid dimensions and a positive replay length")
    run = Trial(row, count, d, limit, echo)
    while True:
        try:
            run.control.dispatch(run.flags(), run.sense, run.log)
        except rhythm.Done:
            return run
        rates, west = run.control.motion()
        run.advance(rates, west, single)


def validate(program, word, trial):
    """Compare all witness visits with a separate symbolic chronology."""
    if trial.echo or not trial.alarms:
        rhythm.validate(program, word, trial)
    elif trial.strip.tick != trial.alarms[0]:
        raise AssertionError("Late stop")
    q = Board(0, header(program))
    origin = q.P*launch(0, word)
    tape = word
    inputs, visits = [], []
    offsets = q.offsets(3*(len(word)+sum(e.tag == "write" for e in trial.events))+3)

    def lag(rank):
        return (offsets[rank]-2)//2

    def event(age, rank, k, yes):
        visits.append((age*q.P-origin+lag(rank), -3-2*lag(rank), -3-2*lag(k+2), yes))

    for n in range(trial.limit):
        u = 8**n
        k = 3*(n+len(tape))
        unit = 1 << k
        if not tape:
            close = lag(k+1) == lag(k+2)
            event(140*unit, k+1, k, close)
            if not close or trial.echo:
                inputs.append(0)
                if n+1 < trial.limit:
                    event(220*unit, k+2, k, True)
                    if trial.echo:
                        inputs.append(None)
            break
        head = int(tape[0])
        if not head:
            event(128*unit+launch(3*n, tape)+11*u, 3*n+1, k, False)
        inputs.append(head)
        tape = tape[1:]+(program.rules[n % len(program.rules)] if head else "")
    if inputs != [e.args[1] for e in trial.commands]:
        raise AssertionError(("read", inputs))
    for actual, expected in zip(trial.visits, visits, strict=True):
        t, front, rear, alarm = expected
        if ((t, front, rear, alarm) !=
                (actual.tick, actual.front, actual.rear, actual.args[1]) or
                (actual.args[0] != 2) != alarm or alarm != (front == rear)):
            raise AssertionError(("origin", actual, expected))
    if trial.alarms != [t for t, _, _, alarm in visits if alarm]:
        raise AssertionError(("alarm", visits, trial.alarms))
    for tag, shape, pos in trial.paths:
        if tag in ("back", "write", "return"):
            goal = pos[WITNESS] if shape == "together" else 0
            if pos[PILOT] != goal or pos[WITNESS] <= 0:
                raise AssertionError(("write", tag, shape, pos))


def verify(program, word, trial, backend="auto"):
    """Direct replay of every observed pair. Include write differences for full traces."""
    validate(program, word, trial)
    if trial.echo or not trial.alarms:
        return rhythm.verify(program, word, trial, backend)
    probes = sorted({(t, i, 2) for t, i, _ in trial.strip.samples})
    name, bits = sample(trial.strip.row, probes, backend)
    answers = dict(zip(probes, bits, strict=True))
    for t, i, raw in trial.strip.samples:
        if answers[t, i, 2] != raw:
            raise AssertionError(("probe", t, i, raw))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--events", type=int, default=4)
    parser.add_argument("--single", action="store_true", help="advance one tick at a time")
    parser.add_argument("--echo", action="store_true", help="continue for the old echo check")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    trial = observe(encode(p, args.word, args.backend), len(p.rules), len(header(p)),
                    args.events, args.single, args.echo)
    validate(p, args.word, trial)
    for e in trial.visits:
        print(e.tick, e.tag, ("00", "10", "01", "11")[e.args[0]], "front ray", e.front)
    print("alarms", trial.alarms, "last tick", trial.strip.tick,
          "sampled pairs", len(trial.strip.samples))
    if args.verify:
        print("direct replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
