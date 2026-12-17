"""Actual Siren launch arithmetic and a shorter physical routing experiment.

The real taps and command dates are far too large to replay. The small
experiment fits independent chosen gaps, retaining each earlier local
test and using one unmodified Rule 30 orbit per input. Interventions use
separate diagnostic copies.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass.siren.compass_siren import FLAG, encode, target, trace
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import first, sample
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import PACKET


PROGRAM = Target(Program(("", "01")), 0)
HEADER = "".join(target(PROGRAM).program.rules)
RATE = 1 << 18
GATES = {1: (7, 35, (3, 2, 1, 2, 1)),
         2: (4, 4, (0, 3, 0)),
         3: (3, 4, (0, 3, 0))}


def commands(n, live):
    """Check the exact source, all copy boundaries and selected launch dates."""
    if n < 0:
        raise ValueError("expected n >= 0")
    word = "0100" if live else "010"
    indices = [21+96*j for j in range(n+1)]+[22+96*(n+1)]
    events = list(trace(PROGRAM, word, indices[-1]+1))
    if len(events) != indices[-1]+2:
        raise AssertionError("unexpected exhaustion")
    for i in range(20, indices[-1], 4):
        if not live and events[i].tape != FLAG*((i-20)//4+1):
            raise AssertionError("flag generation")
        if live and events[i].burst:
            raise AssertionError("false source mark")
    output = []
    for k in indices:
        a = events[k].tape[:2]
        if a != ("00" if live else "10" if k == indices[-1] else "11"):
            raise AssertionError("wrong operands")
        t = 5*RATE*(age(k, events[k].tape)-age(0, encode(word)))
        u = 5*RATE*(age(k+1, events[k+1].tape)-age(0, encode(word)))
        if t+4*RATE*(1 << k)+77 >= u:
            raise AssertionError("not enough time to complete the local test")
        output.append((k, a, t))
    return output


@dataclass(frozen=True)
class Contact:
    t: int
    head: int
    gap: int
    a: int
    b: int

    @property
    def flight(self):
        return max(self.gap-2, 0)//2

    @property
    def gate(self):
        return GATES[self.gap-2*self.flight]

    @property
    def mouth(self):
        return self.head-self.gap-self.gate[0]

    @property
    def date(self):
        return self.t+self.flight+len(self.gate[2])

    def strip(self, width):
        """Bits from mouth-width through the head at the launch."""
        span, prefix, drive = self.gate
        target = (wall(PHASE)*((width+532)//533))[:width-30][::-1]
        target += f"{STOCK:030b}"[::-1]
        section = backward(target, drive)+f"{prefix:0{span}b}"[::-1]
        west = backward(section, (self.b,)*self.flight)
        return west+str(self.b)+"0"*(self.gap-1)+str(self.a)


def compile_row(gaps, live=False):
    """Use shorter dates and prescribed site separations instead of the Binary taps."""
    if len(gaps) < 2 or min(gaps) <= 0:
        raise ValueError("expected two or more positive gaps")
    seq = commands(len(gaps)-2, live)
    x = HEADER
    jobs = []
    head, t = 0, 1
    for i, gap in enumerate(gaps):
        a, b = map(int, seq[i][1])
        w = Contact(t, head, gap, a, b)
        jobs.append(w)
        # The eastern half of every already fitted launch remains fixed.
        width = 175
        if i == len(gaps)-1:
            links = w.date+1
            shift = w.mouth-31+w.date-41*links
            width = w.mouth-shift+327+533
        y = int(x[::-1], 2)
        drive = []
        for _ in range(t):
            drive.append(y & 3)
            y ^= (y >> 1) | (y >> 2)
        x = backward(w.strip(width), drive)+x
        head, t = w.mouth-width-1, w.date+73
    if x[:533] != wall(0)[::-1]:
        raise AssertionError("western boundary")
    return Row(x[533:], -327, wall(0), "0"), jobs, shift, jobs[-1].date+72+129*links


def verify(gaps, live=False, backend="auto"):
    row, jobs, shift, due = compile_row(gaps, live)
    for w in jobs:
        start = w.t+w.head-shift
        station = w.date+w.mouth-31-shift
        pin = start-w.gap
        q = [(w.t+t, pin+t, 1+w.gap-2*t) for t in range(w.flight+1)]
        _, paths = sample(row, q, backend)
        for t, p in enumerate(paths):
            if p != str(w.b)+"0"*(w.gap-2*t-1)+str(w.a):
                raise AssertionError("lost generated bit")
        q = [(w.date, station+1, 31)]+[(w.date+t, station, 17) for t in range(73)]
        for edit in (False, True):
            flip = (w.t+w.flight, pin+w.flight) if edit else None
            mode, (word, *film) = sample(row, q, backend, flip=flip)
            passes = w.a and (w.b == edit)
            if int(word[::-1], 2) != STOCK+((not passes) << 30):
                raise AssertionError("computed wire")
            hits = [t for t, y in enumerate(film) if y.startswith("01")]
            if hits != ([72] if passes else []):
                raise AssertionError(("bad local response", w, edit, hits))
            if passes and int(film[-1][1:][::-1], 2) != PACKET:
                raise AssertionError("bad packet")
    for edit in (False, True):
        flip = (w.t, start) if edit else None
        _, hit = first(row, "01", due+15, backend, flip=flip)
        if hit != (due if live == edit else None):
            raise AssertionError(("bad fixed response", live, edit, hit))
    return mode, len(row.data), due


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--gaps", type=int, nargs="+", default=[1, 2, 3, 17, 32, 7])
    args = parser.parse_args()
    for case in (False, True):
        jobs = commands(len(args.gaps)-2, case)
        print("launches", [(k, v, t.bit_length()) for k, v, t in jobs], flush=True)
        print("short replay", verify(args.gaps, case, args.backend), flush=True)
