"""One instantaneous front pair test per new Queue width.

A rear clock return arms the test. Check for departure from 01
on the next origin flag of either front walker. On writes, the
second front walker follows the writer at one of two speeds.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board
from research.forward.rhythm import forward_rhythm as rhythm
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


class Control(rhythm.Control):
    """The test itself uses neither walker identities nor read mode."""
    def __init__(self, table):
        super().__init__(table)
        self.armed = False
        self.ratio = None

    def issue(self, sense, log):
        # Use the two cells already under the front pair before each write.
        self.ratio = 1 if sense("front") == 2 else 2
        log("follow", self.ratio)
        super().issue(sense, log)

    def motion(self):
        rates, west = super().motion()
        if self.mode in ("wait", "rapid", "home"):
            rates[self.front.lead] = self.ratio*rates[self.front.spare]
        return rates, west

    def steer(self, home, sense, log):
        if self.phase == "whole" and self.index == 1 and home[self.rear.lead]:
            self.armed = True
            log("arm")
        super().steer(home, sense, log)

    def dispatch(self, home, sense, log):
        if self.armed and (home[self.front.lead] or home[self.front.spare]):
            self.armed = False
            raw = sense("front")
            log("knock", raw, raw != 2)
        super().dispatch(home, sense, log)


class Trial(rhythm.Trial):
    """Keep the alarm and walker information separate from control."""
    def __init__(self, row, count, d, limit, echo):
        super().__init__(row, count, d, limit)
        self.control = Control(self.control.table)
        self.echo = echo
        self.checks = []
        self.alarms = []

    def log(self, tag, *args):
        if tag not in ("arm", "follow", "knock", "back"):
            super().log(tag, *args)
            return
        clock = self.control.front
        extra = (self.position[clock.lead], self.position[clock.spare])
        e = rhythm.Event(self.strip.tick, self.rays["front"], self.rays["rear"],
                         tag, args+extra)
        self.checks.append(e)
        if tag == "back":
            super().log(tag, *args)
        if tag == "knock" and args[1]:
            self.alarms.append(e.tick)
            if not self.echo:
                raise rhythm.Done


def observe(row, count, d, limit, single=False, echo=False):
    if min(count, d, limit) < 1 or d % count:
        raise ValueError("Need valid dimensions and a positive replay length")
    run = Trial(row, count, d, limit, echo)
    while True:
        flags = tuple(x == 0 for x in run.position)
        try:
            run.control.dispatch(flags, run.sense, run.log)
        except rhythm.Done:
            return run
        rates, west = run.control.motion()
        run.advance(rates, west, single)


def validate(program, word, trial):
    """Check the physical return order against a separate symbolic run."""
    if trial.echo or not trial.alarms:
        rhythm.validate(program, word, trial)
    elif trial.strip.tick != trial.alarms[0]:
        raise AssertionError("Late alarm")
    q = Board(0, header(program))
    origin = q.P*launch(0, word)
    tape = word
    digits = []
    inputs = []
    halt = False
    k = 3*len(word)
    for n in range(trial.limit):
        if not tape:
            inputs.append(0)
            halt = n+1 < trial.limit
            if halt and trial.echo:
                inputs.append(None)
            break
        b = int(tape[0])
        inputs.append(b)
        out = program.rules[n % len(program.rules)] if b else ""
        digits.extend((q.P*8**(n+1), int(v)) for v in out)
        tape = tape[1:]+out
    if inputs != [e.args[1] for e in trial.commands]:
        raise AssertionError(("commands", inputs))
    offsets = q.offsets(k+3*len(digits)+3)
    checks = iter(trial.checks)

    def take(tag):
        event = next(checks, None)
        if not event or event.tag != tag:
            raise AssertionError((tag, event))
        return event

    def gate(rank):
        r = take("arm")
        h = take("knock")
        unit = q.P*(1 << rank)
        lag = (offsets[rank+2]-2)//2
        if r.tick != 144*unit-origin+lag or r.tick >= h.tick or 0 in r.args:
            raise AssertionError(("arm", r, h))
        if h.front != r.front or h.rear != r.rear or h.args[-2] != 0 or h.args[-1] == 0:
            raise AssertionError(("first", r, h))
        return h

    for u, bit in digits:
        a = take("follow")
        ratio, initial, zero = a.args
        h = gate(k)
        b = take("back")
        if initial != 8*u or zero or b.args[2:] != (initial, 0):
            raise AssertionError(("restore", a, b))
        if ratio not in (1, 2) or b.tick-h.tick != 4*u//ratio or h.args[-1]*ratio != -initial:
            raise AssertionError(("return", h, b))
        if h.args[:2] != (2, False) or b.args[1] != bit:
            raise AssertionError(("write", h, b))
        k += 3
    if halt:
        h = gate(k)
        lag = (offsets[k+2]-2)//2
        if trial.touches != [140*q.P*(1 << k)-origin+lag] or h.front != h.rear:
            raise AssertionError(("meeting", h, trial.touches))
        if (h.tick != trial.touches[0]+64*q.P*(1 << k) or h.args[0] == 2 or
                not h.args[1] or trial.alarms != [h.tick]):
            raise AssertionError(("alarm", h, trial.alarms))
    elif trial.alarms or trial.touches:
        raise AssertionError("Premature alarm")
    if next(checks, None) is not None:
        raise AssertionError("Unexpected extra checks")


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
    for e in trial.checks:
        if e.tag != "knock":
            continue
        print(e.tick, e.tag, ("00", "10", "01", "11")[e.args[0]], "front ray", e.front)
    print("alarms", trial.alarms, "last tick", trial.strip.tick,
          "sampled pairs", len(trial.strip.samples))
    if args.verify:
        print("direct replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
