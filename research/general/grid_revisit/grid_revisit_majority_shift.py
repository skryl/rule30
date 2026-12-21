"""A broken oscillator controls an instruction stream and a fixed Rule 30 alarm.

The probe positions are diagnostic. The stationary receiver watches a single
word, without a clock or a count. Each prepared row uses just one raw bit per
weight. Optional interventions take place after the samples of their tick.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_digit as digit
from research.general.grid_revisit.grid_revisit_majority_higher import Panel, payload
from research.general.grid_revisit.grid_revisit_visit import feed
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lamp_stop import borrow, borrow_dock as dock, borrow_script as script
from research.general.lookup import weighted
from research.general.orbits.orbits import EXE, ports, sample
from research.general.rule30.rule30 import Row

WORD = 0x33F3
WAVE = ("121200121220000122002121222212122201220121212122"
        "020021212121212020212220212122021212121212222212")
PILOT = WAVE + WAVE[:9]
CLOCK = WAVE[9:] + WAVE[:9]


def memory(i, width):
    """Aligned memory after i clock periods on a blank prefix."""
    if min(i, width) < 0:
        raise ValueError("negative count or width")
    mask, x = (1 << width)-1, 0
    for _ in range(i):
        x = feed(x, CLOCK) & mask
    return x


@lru_cache(maxsize=32)
def index(k):
    """First changed ray after 2**k periods. Only used to inspect the orbit."""
    if k < 0:
        raise ValueError("negative digit")
    width = 8+4*k
    while True:
        x = memory(1 << k, width)
        if x:
            return (x & -x).bit_length()-1
        width *= 2


def stage(radius, tail):
    """Clear 2*radius cells, then deliver the requested western tail."""
    if radius < 1:
        raise ValueError("need at least one ordinary oscillator step")
    blank = "0"*radius
    y = feed(3, blank) & ((1 << (2*radius))-1)
    stock = unscan(blank, f"{y:0{2*radius}b}"[::-1]+tail)
    result = unscan("2", stock)
    if not result.startswith("00"*radius):
        raise AssertionError("bad oscillator corridor")
    return result


@dataclass(frozen=True)
class Board:
    template: Row
    pins: tuple[int, ...]
    start: int
    origin: int
    radius: int
    deadline: int | None

    def row(self, value):
        if not 0 <= value < 1 << len(self.pins):
            raise ValueError("input does not fit")
        cells = bytearray(self.template.data, "ascii")
        for j, p in enumerate(self.pins):
            cells[p-self.template.start] = 48 + ((value >> j) & 1)
        return Row(cells.decode(), self.template.start, self.template.left, self.template.right)


@lru_cache(maxsize=6)
def install(weights, radius, jobs, alarm=False):
    """All inverses use the program and constants alone. Load input bits last."""
    pulses = (1,) + tuple(8*w for w in weights)
    base = weighted.launch(pulses)
    start = base.ticks+digit.DELAY[0]+105
    begin = start+radius+1
    word = script.code(jobs)
    d = begin+len(word)+1
    if alarm:
        word += (f"{dock.post(d, 1)[0]:02b}",)
    raw = f"{WORD:015b}"[::-1]+unscan(PILOT, stage(radius, borrow.fit(word)[::-1]))
    launch = weighted.launch(pulses, payload(Panel(int(raw[::-1], 2), len(raw), ()), 0))
    template = launch.row(1)
    n = launch.cut+digit.WIDTH[0]
    # At start, this site and its eastern neighbor form the incoming pair.
    origin = start-n-14
    shift = dock.origin(d)-begin+radius-1-origin if alarm else 0
    if alarm:
        if template.start+shift != dock.origin(d)-2*d:
            raise AssertionError("inconsistent receiver placement")
        template = dock.assemble(d, template.data.ljust(2*d, "0"))
    return Board(template, tuple(p+shift for p in launch.pins[1:]), start, origin+shift,
                 radius, d if alarm else None)


@dataclass(frozen=True)
class Trace:
    engine: str
    start: int
    site: int
    signal: str
    oscillator: tuple[str, ...]
    states: str
    answers: tuple[str, ...]
    writes: str
    later: tuple[str, ...]
    reports: tuple[int, ...] | None
    first: int | None

    def stopped(self):
        """First failure of the normal oscillator transition on the later sweep."""
        for u, (a, b) in enumerate(zip(self.later, self.later[1:])):
            if b != ("01" if a == "00" else "00"):
                return u
        return None


def replay(weights, value, radius=8, jobs=(), *, alarm=False, scan=False,
           repair=False, flip=None, backend="auto"):
    """One raw orbit. The writes are an external count read at contact.

    Set repair to flip the incoming operand of the first transition.
    A flip at offset u changes only the eastern oscillator cell at that age.
    """
    if scan and not alarm:
        raise ValueError("scan requires the stationary receiver")
    if flip is not None and (repair or not 2 <= flip <= radius+1):
        raise ValueError("choose a single oscillator flip from 2 to radius+1")
    if alarm and (backend == "python" or (backend == "auto" and not EXE.is_file())):
        raise RuntimeError("build orbit_fast to install the stationary receiver")
    weights, jobs = tuple(weights), tuple(jobs)
    board = install(weights, radius, jobs, alarm)
    row = board.row(value)
    t, p = board.start, board.origin
    signal = (t, p, 2)
    oscillator = [(t+u, p+2-u, 2) for u in range(radius+2)]
    serial = [(t+radius+1, p+2-radius, 1)]
    answers = []
    for job in jobs:
        tick, site, _ = serial[-1]
        if isinstance(job, script.Sub):
            answers.append([(tick+u, site-u, 1) for u in range(1, job.ticks(), 3)])
        serial.append((tick+job.ticks(), site-job.ticks(), 1))
    # The count affects only the diagnostic windows, never the program.
    count = sum(w*((value >> j) & 1) for j, w in enumerate(weights))
    off = 96*count
    writes = [(t+off+u, p+off-u, 2) for u in range(1, radius+1)]
    later = [(t+off+u, p+off+2-u, 2) for u in range(radius+2)]
    alerts = []
    if alarm:
        date = dock.date(board.deadline)
        alerts = [(u, dock.SITE, len(dock.MARKER)) for u in range(date-1, date+2)]
    probes = [w for answer in answers for w in answer]
    windows = sorted(set(oscillator+serial+writes+[signal]+alerts+later+probes))
    edit = (t, p+1) if repair else ((t+flip, p+3-flip) if flip is not None else None)
    engine, values = sample(row, windows, backend, flip=edit)
    seen = dict(zip(windows, values, strict=True))
    hits = tuple(u[0] for u in alerts if seen[u] == dock.MARKER) if alarm else None
    first = None
    if scan:
        _, match = ports(row, dock.MARKER, date+1, 1, backend, site=dock.SITE, flip=edit)
        first = match[0] if match is not None else None
    return Trace(engine, t, p, seen[signal], tuple(seen[w] for w in oscillator),
                 "".join(seen[w] for w in serial),
                 tuple("".join(seen[w] for w in answer) for answer in answers),
                 "".join(seen[w][::-1] for w in writes), tuple(seen[w] for w in later),
                 hits, first)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("value", type=int)
    p.add_argument("jobs", nargs="*", type=script.parse)
    p.add_argument("--weights", nargs="+", type=int, default=(1, 2, 4))
    p.add_argument("--radius", type=int, default=8)
    p.add_argument("--backend", default="auto")
    p.add_argument("--alarm", action="store_true")
    p.add_argument("--scan", action="store_true")
    p.add_argument("--repair", action="store_true")
    p.add_argument("--flip", type=int)
    args = p.parse_args()
    print(replay(args.weights, args.value, args.radius, args.jobs,
                 alarm=args.alarm or args.scan, scan=args.scan, repair=args.repair,
                 flip=args.flip, backend=args.backend))


if __name__ == "__main__":
    main()
