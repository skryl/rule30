"""Queue halt by a shared zero.

The two right probes test one joint physical site. The alarm
has no clock, side selector, controller mode or sampling gap.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import Board, period
from research.forward.rhythm import forward_rhythm as rhythm
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def header_rays(d, tick):
    """Fixed front itinerary through the header and the first meeting."""
    first = 2*period(d)-1
    stop = 16*period(d)
    if tick >= stop:
        return -2, -2
    if tick == stop-1:
        return 0, -2
    return d+1-min(d, max(tick-first, 0)), -2


@dataclass(frozen=True)
class Joint:
    tick: int
    site: int
    bit: int


class Trial(rhythm.Trial):
    def __init__(self, row, count, d, limit):
        super().__init__(row, count, d, limit)
        self.joint = []
        self.alarms = []

    def test(self):
        # Both right probes are at (tick + their left ray + 1).
        # The Boolean coincidence is a local sensor input.
        if self.rays["front"] != self.rays["rear"]:
            return
        r = self.rays["front"]+1
        strip = self.strip
        if r < strip.bottom:
            strip._cover(r-63)
        bit = (strip.bits >> (r-strip.bottom)) & 1
        self.joint.append(Joint(strip.tick, strip.tick+r, bit))
        if not bit:
            self.alarms.append(strip.tick)


def observe(row, count, d, limit, single=False, echo=False):
    if min(count, d, limit) < 1 or d % count:
        raise ValueError("Need valid dimensions and a positive replay length")
    run = Trial(row, count, d, limit)
    # During the fixed header scan the rays are distinct until the
    # present tick. The ordinary steering procedure is unchanged.
    while True:
        if not run.alarms:
            run.test()
            if run.alarms and not echo:
                return run
        flags = tuple(x == 0 for x in run.position)
        try:
            run.control.dispatch(flags, run.sense, run.log)
        except rhythm.Done:
            return run
        rates, west = run.control.motion()
        # Moving west or sharing a ray requires an individual tick.
        # Otherwise both rays are held and a meeting is impossible.
        together = run.rays["front"] == run.rays["rear"]
        run.advance(rates, west, single or (together and not run.alarms))


def validate(program, word, trial):
    """Audit the first joint zero against the tape and exact geometry."""
    if not trial.alarms or trial.commands and trial.commands[-1].args[1] is None:
        rhythm.validate(program, word, trial)
    q = Board(0, header(program))
    if header_rays(len(q.data), q.P) != (-2, -2):
        raise AssertionError("Header")
    expected = [Joint(q.P, q.P-2, 1)]
    tape = word
    for n in range(trial.limit):
        if tape:
            tape = tape[1:]+(program.rules[n % len(program.rules)] if tape[0] == "1" else "")
            continue
        k = 3*n
        offsets = q.offsets(k+3)
        lag = (offsets[k+2]-2)//2
        near = lag == (offsets[k+1]-2)//2
        if near or n+1 < trial.limit:
            age = (130 if near else 140)*(1 << k)
            tick = (age-launch(0, word))*q.P+lag
            site = tick-2-2*lag
            if not near and offsets[k+2] % 2:
                expected.append(Joint(tick, site, 1))
                tick, site = tick+1, site+1
            expected.append(Joint(tick, site, 0))
        break
    if expected != trial.joint:
        raise AssertionError(("meetings", expected, trial.joint))
    if trial.alarms != [e.tick for e in expected if not e.bit]:
        raise AssertionError(("alarm", trial.alarms))


def verify(program, word, trial, backend="auto"):
    """Independent replay of all shared bits, sampled pairs and complete writes."""
    validate(program, word, trial)
    checks = []
    if not trial.alarms or trial.commands and trial.commands[-1].args[1] is None:
        checks = rhythm.validate(program, word, trial)
    tests = [(t, i, raw) for t, i, raw in trial.strip.samples]
    tests.extend((e.tick, e.site, str(e.bit)) for e in trial.joint)
    changed = [((u, u+r, trial.strip.d+2-r), (v, v+r, trial.strip.d+2-r))
               for u, v, r in checks]
    windows = sorted({(t, site, len(bits)) for t, site, bits in tests}.union(
        window for pair in changed for window in pair))
    name, data = sample(trial.strip.row, windows, backend)
    answers = dict(zip(windows, data, strict=True))
    for t, site, raw in tests:
        if answers[t, site, len(raw)] != raw:
            raise AssertionError(("probe", t, site, raw))
    for start, end in changed:
        a, b = answers[start], answers[end]
        if a[0] == b[0] or a[1:] != b[1:]:
            raise AssertionError(("write", start, end))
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
    for e in trial.joint:
        print(e)
    print("alarms", trial.alarms, "last tick", trial.strip.tick,
          "sampled pairs", len(trial.strip.samples))
    if args.verify:
        print("direct replay", verify(p, args.word, trial, args.backend))


if __name__ == "__main__":
    main()
