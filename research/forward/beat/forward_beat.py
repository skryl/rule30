"""Detect a Queue halt by a transition at the front pair.

Split the first ordinary interval after the rear rise into two
short intervals. On the two returns test not-01 followed by 01,
without asking which command, leg or physical sites these are.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board
from research.forward.rhythm import forward_rhythm as rhythm
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


class Control(rhythm.Control):
    """One additional bit and two new rear clock phases."""
    def steer(self, home, sense, log):
        if home[self.rear.lead]:
            if self.phase == "first":
                self.rear.exchange()
                self.phase = "second"
                raw = sense("front")
                self.latch = raw != 2  # the left site occupies the low bit
                log("first", raw)
                return
            if self.phase == "second":
                raw = sense("front")
                log("second", raw, self.latch and raw == 2)
        super().steer(home, sense, log)
        if self.phase == "whole" and self.index == 1:
            self.phase = "first"

    def motion(self):
        rates, west = super().motion()
        if self.mode != "survey" and self.phase in ("first", "second"):
            self.rear.speeds(rates, 128, 128)
        return rates, west


class Trial(rhythm.Trial):
    """Physical environment, alarm wire, and optional echo audit."""
    def __init__(self, row, count, d, limit, echo):
        super().__init__(row, count, d, limit)
        self.control = Control(self.control.table)
        self.echo = echo
        self.probes = []
        self.alarms = []

    def log(self, tag, *args):
        if tag not in ("first", "second"):
            super().log(tag, *args)
            return
        e = rhythm.Event(self.strip.tick, self.rays["front"], self.rays["rear"], tag, args)
        self.probes.append(e)
        if tag == "second" and args[1]:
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
    """Post-run diagnostics. None of these tests steer a walker."""
    if trial.echo or not trial.alarms:
        rhythm.validate(program, word, trial)
    else:
        if trial.strip.tick != trial.alarms[0]:
            raise AssertionError("Late alarm")
        tape = word
        inputs = []
        for j in range(trial.limit):
            if not tape:
                inputs.append(0)
                break
            head = int(tape[0])
            inputs.append(head)
            tape = tape[1:] + (program.rules[j % len(program.rules)] if head else "")
        if tape or [e.args[1] for e in trial.commands] != inputs or len(inputs) >= trial.limit:
            raise AssertionError("Spurious alarm")
    q = Board(0, header(program))
    origin = q.P*launch(0, word)
    starts = [e for e in trial.events if e.tag == "write"]
    ends = [e for e in trial.events if e.tag == "back"]
    count = len(starts)
    if len(ends) != count or len(trial.probes) != 2*(count+len(trial.touches)):
        raise AssertionError("Incomplete sampling")
    offsets = q.offsets(3*(len(word)+count)+3)
    alarms = []
    for j, (a, b) in enumerate(zip(trial.probes[::2], trial.probes[1::2], strict=True)):
        k = 3*(len(word)+j)
        unit = q.P*(1 << k)
        lag = (offsets[k+2]-2)//2
        if (a.tag, b.tag) != ("first", "second") or (a.tick, b.tick) != (
                140*unit-origin+lag, 144*unit-origin+lag):
            raise AssertionError(("clock", j, a, b))
        if a.rear != -3-2*lag or a.rear != b.rear or a.front != b.front:
            raise AssertionError(("motion", j, a, b))
        if j < count:
            if not starts[j].tick < a.tick < b.tick < ends[j].tick:
                raise AssertionError(("interval", j, a, b))
            if a.front <= a.rear or b.args != (a.args[0], False):
                raise AssertionError(("early", j, a, b))
        else:
            if [a.tick] != trial.touches or a.front != a.rear:
                raise AssertionError(("meeting", a))
            if a.args[0] == 2 or b.args != (2, True):
                raise AssertionError(("transition", a, b))
            alarms.append(b.tick)
    if trial.alarms != alarms:
        raise AssertionError(("alarm", trial.alarms, alarms))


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
    for e in trial.probes:
        print(e.tick, e.tag, ("00", "10", "01", "11")[e.args[0]], "front ray", e.front)
    print("alarms", trial.alarms, "last tick", trial.strip.tick,
          "sampled pairs", len(trial.strip.samples))
    if args.verify:
        print("direct replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
