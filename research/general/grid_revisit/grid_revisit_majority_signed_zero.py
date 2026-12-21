"""A signed counter comparison followed by arithmetic on the same orbit.

Both layouts use one raw operand per signed command. In mode_layout the
four final cells allow additional literal controls. In layout they are part
of a prescribed stock, followed by a serial program and optional detector.
Every diagnostic window is fixed before reading the count. Only trials
marked as interventions edit an orbit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_majority_shift as shift
from research.general.grid_revisit import grid_revisit_majority_signed as signed
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.lamp_stop import borrow, borrow_script as script, borrow_dock as dock
from research.general.orbits.orbits import sample, ports, EXE
from research.general.rule30.rule30 import Row, binary


CLOCK = "212220212221"
OTHER = "202121221212"


def mode_layout(program, bits, mode=0, operand=0):
    """Four added controls in ray order a, NOT a, a, v. The first replaces a fixed bit."""
    if mode not in (0, 1) or operand not in (0, 1):
        raise ValueError("expecting binary controls")
    row = signed.layout(program).load(bits)
    head = f"{operand}{mode}{1-mode}{mode}"
    return Row(head+row.data[1:], row.start-3)


@lru_cache(maxsize=6)
def layout(program, radius, jobs, alarm=False):
    """Assemble instructions before placing input pins. No count is used."""
    if set(program)-signed.CODES.keys():
        raise ValueError("unknown signed command")
    if radius < 1:
        raise ValueError("positive radius required")
    if alarm and not EXE.is_file():
        raise RuntimeError("build orbit_fast for the stationary receiver")
    m = len(program)
    t = signed.date(m)
    word = script.code(jobs)
    d = t+1+radius+len(word)+1
    if alarm:
        word += (f"{dock.post(d, 1)[0]:02b}",)
    tail = shift.stage(radius, borrow.fit(word)[::-1])
    stock = unscan(Q*(3+14*m)+"20020", "11"+tail)
    raw = signed.HEADER+"".join(signed.record(o, 0) for o in program)+stock
    x = int(raw[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    data = f"{x % (1 << len(raw)):0{len(raw)}b}"
    z = dock.origin(d)-t-1 if alarm else 0
    template = Row(data, z+signed.center(m)-len(raw)+1)
    if alarm:
        if template.start != dock.origin(d)-2*d:
            raise AssertionError("incorrect Dock placement")
        template = dock.assemble(d, data.ljust(2*d, "0"))
    pins = tuple(z+signed.pin(program, j) for j in range(m))
    if any(template[j] for j in pins):
        raise AssertionError("nonzero initial pin")
    return shift.Board(template, pins, t, z-1, radius, d if alarm else None)


@dataclass(frozen=True)
class Slot:
    tick: int
    site: int
    mark: int
    emitted: str
    write: str
    gated: str
    further: int
    memory: str


def probes(t, p, j, width):
    u, q = t+12*j, p+12*j
    windows = [(u+4, q+5, 1), (u+1, q+1, 2), (u+2, q, 2),
               (u+3, q-1, 2), (u+4, q-1, 1)]
    if width:
        windows.append((u, q-width, width))
    return windows


def slot(seen, t, p, j, width):
    flag, a, b, c, d, *rest = (seen[w] for w in probes(t, p, j, width))
    return Slot(t+12*j, p+12*j, int(flag), a, b, c, int(d),
                rest[0][::-1] if rest else "")


@dataclass(frozen=True)
class Mode:
    engine: str
    count: int
    slots: tuple[Slot, ...]
    corrected: tuple[Slot, ...]


def mode_trial(program, bits, mode=0, operand=0, *, backend="auto"):
    """Flip only the first emitted comparison on the second run."""
    m = len(program)
    row = mode_layout(program, bits, mode, operand)
    t, p = signed.date(m), -1
    windows = sorted({w for j in range(m+1) for w in probes(t, p, j, 0)})
    engine, cells = sample(row, windows, backend)
    actual = dict(zip(windows, cells, strict=True))
    i = next((j for j in range(m+1) if int(actual[probes(t, p, j, 0)[0]]) == mode), None)
    if i is None:
        raise ValueError("no terminal slot")
    slots = tuple(slot(actual, t, p, j, 0) for j in range(i+1))
    count = 2*i+(int(slots[-1].emitted[1]) ^ mode)
    _, changed = sample(row, windows, backend, flip=(t+1, p+2))
    seen = dict(zip(windows, changed, strict=True))
    edited = tuple(slot(seen, t, p, j, 0) for j in range(i+1))
    return Mode(engine, count, slots, edited)


@dataclass(frozen=True)
class Trace:
    engine: str
    slots: tuple[Slot, ...]
    phases: tuple[str, ...]
    states: str
    answers: tuple[str, ...]
    reports: tuple[int, ...] | None
    first: int | None

    def count(self):
        """An external readout. The emitter and detector do not use this function."""
        for i, v in enumerate(self.slots):
            if not v.mark:
                return 2*i+int(v.emitted[1])
        raise ValueError("no terminal slot")


def replay(program, bits, radius=8, jobs=(), *, alarm=False, scan=False,
           flip=False, backend="auto"):
    """The optional flip changes just the first emitted high or low comparison."""
    if len(binary(bits)) != len(program):
        raise ValueError("one input per signed command required")
    if scan and not alarm:
        raise ValueError("scan needs a detector")
    if alarm and backend == "python":
        raise RuntimeError("use the native runner for the stationary receiver")
    jobs = tuple(jobs)
    board = layout(program, radius, jobs, alarm)
    row = board.row(int(bits[::-1] or "0", 2))
    t, p = board.start, board.origin
    groups = [probes(t, p, j, 2*radius) for j in range(len(program)+1)]
    stages = [(t+1+radius, p+2-radius, 1)]
    reads = []
    for job in jobs:
        u, q, _ = stages[-1]
        if isinstance(job, script.Sub):
            reads.append([(u+k, q-k, 1) for k in range(1, job.ticks(), 3)])
        stages.append((u+job.ticks(), q-job.ticks(), 1))
    phases = [(t+j, p+2-j, 2) for j in range(radius+2)]
    alerts = []
    if alarm:
        d = dock.date(board.deadline)
        alerts = [(j, dock.SITE, len(dock.MARKER)) for j in range(d-1, d+2)]
    windows = sorted({w for group in groups+reads+[stages, phases, alerts] for w in group})
    edit = (t+1, p+2) if flip else None
    engine, data = sample(row, windows, backend, flip=edit)
    seen = dict(zip(windows, data, strict=True))
    hits = tuple(w[0] for w in alerts if seen[w] == dock.MARKER) if alarm else None
    first = None
    if scan:
        _, match = ports(row, dock.MARKER, d+1, 1, backend, site=dock.SITE, flip=edit)
        first = match[0] if match is not None else None
    return Trace(engine, tuple(slot(seen, t, p, j, 2*radius) for j in range(len(program)+1)),
                 tuple(seen[w] for w in phases), "".join(seen[w] for w in stages),
                 tuple("".join(seen[w] for w in word) for word in reads), hits, first)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("program")
    ap.add_argument("bits")
    ap.add_argument("jobs", nargs="*", type=script.parse)
    ap.add_argument("--mode", type=int, choices=[0, 1])
    ap.add_argument("--operand", type=int, default=0)
    ap.add_argument("--alarm", action="store_true")
    ap.add_argument("--scan", action="store_true")
    ap.add_argument("--radius", type=int, default=8)
    ap.add_argument("--flip", action="store_true")
    ap.add_argument("--backend", default="auto")
    opt = ap.parse_args()
    if opt.mode is not None:
        if opt.jobs or opt.alarm or opt.scan or opt.flip:
            ap.error("the four-cell mode layout has a separate intervention test")
        x = mode_trial(opt.program, opt.bits, opt.mode, opt.operand, backend=opt.backend)
        print(x.engine, "count", x.count)
        for j, (a, b) in enumerate(zip(x.slots, x.corrected)):
            print("slot", j, "emitted", a.emitted, "write", a.write, "after flip", b.write)
        return
    y = replay(opt.program, opt.bits, opt.radius, opt.jobs, alarm=opt.alarm or opt.scan,
               scan=opt.scan, flip=opt.flip, backend=opt.backend)
    print(y.engine, "phases", *y.phases)
    print("states", y.states, "differences", *y.answers)
    if not opt.flip:
        print("count", y.count(), "terminal", y.slots[y.count()//2])
    if y.reports is not None:
        print("marker", y.reports, "first", y.first)


if __name__ == "__main__":
    main()
