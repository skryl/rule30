"""Physical Pitch selection with one unconditional data tap per five blocks.

The finite replay leaves the orbit alone. A separate sparse simulation
compares group addresses with Pitch's externally routed child labels.
"""

from functools import lru_cache
from typing import NamedTuple

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_logic.drum_pitch_logic import ENTRY, commands, tables
from research.general.orbits.orbits import sample
from research.penta.pitch.penta_pitch import offset
from research.penta.triad.penta_triad import alert, emit, toggle
from research.general.rule30.rule30 import Row

LEAD = ((0, 1, 2, 2, 2, 3, 2, 2, 3, 12), (0, 8, 16, 3, 2, 2, 3, 12, 8, 12))
SEND = {None: (2, 2, 2, 3, 12), False: (16, 10, 12, 17, 8), True: (4, 9, 10, 2, 3)}
EXIT = (2, 2, 2, 2, 2, 2, 3, 2, 3, 2)


class Slot(NamedTuple):
    report: bool
    queries: tuple
    update: tuple

    def commands(self):
        triples, _ = tables()
        middle = tuple(op for r in self.queries for op in SEND[r])
        ops = LEAD[self.report] + middle + EXIT
        return tuple(q for op in ops for q in triples[op]) + commands(2, self.update)[-30:]


def pitch_slot(machine, token):
    """Compile both possible branches into the same physical control strip."""
    queries = [None]*(machine.D-6)
    for r in (False, True):
        for i, child in enumerate(emit(machine.p, r, token)):
            h = offset(machine.R, r, i, machine.pos[child])
            if not 2 <= h < machine.D-4 or queries[h-2] is not None:
                raise ValueError("invalid or conflicting Pitch address")
            queries[h-2] = r
    # Clear the input lane, keep the phase XOR the controlled toggle.
    change = int(toggle(machine.p, token))
    return Slot(alert(machine.p, token), tuple(queries), (0, 1, change, 1-change))


@lru_cache(maxsize=8)
def prefix(program, backend):
    seq = tuple(q for s in program for q in s.commands()) + tables()[0][0]
    west = strip(seq)
    base = Row(west + f"{ENTRY[0]:020b}"[::-1], -7-len(west))
    first = base.start+17
    return first, sample(base, [(17, first, 5-first)], backend)[1][0]


def replay(program, u, backend="auto", right="0"):
    """Return both raw lamp streams and the successive physical input pairs."""
    program = tuple(program)
    if u not in range(4) or not program:
        raise ValueError("expected a two-bit input and a nonempty program")
    start, text = prefix(program, backend)
    cells = list(text)
    cells[-1-start], cells[2-start] = f"{u:02b}"
    row = Row("".join(cells), start, "0", right)
    boundaries = [0]
    for s in program:
        boundaries.append(boundaries[-1]+6+len(s.queries))
    pins = [(195*k, -90*k-1, 6) for k in boundaries]
    lamps = [(195*k+39*i+8, -90*k-18*i-1, 1)
             for k in range(boundaries[-1]) for i in (2, 4)]
    points = sorted(pins+lamps)
    name, data = sample(row, points, backend)
    raw = dict(zip(points, data))
    trace = tuple(int(raw[p][0]+raw[p][3], 2) for p in pins)
    reports = "".join(raw[p] for p in lamps[::2])
    sends = "".join(raw[p] for p in lamps[1::2])
    if trace[0] != u:
        raise AssertionError(("initial", trace))
    for j, s in enumerate(program):
        lo, hi = boundaries[j:j+2]
        b, q = divmod(trace[j], 2)
        flag = int(s.report and b and not q)
        wanted = "00"+"".join(str(int(b and q == r)) for r in s.queries)+"0000"
        if sends[lo:hi] != wanted or reports[lo:hi] != str(flag)+"0"*(hi-lo-1):
            raise AssertionError(("lamps", j, sends[lo:hi], reports[lo:hi]))
        if trace[j+1] != s.update[trace[j]]:
            raise AssertionError(("register", j, trace))
    return name, trace, reports, sends


class Contact(NamedTuple):
    incoming: int
    phase: int
    reports: str
    sends: str


def assisted(program, initial, backend="auto"):
    """Copy every fourth-offset lamp via an external FIFO.

    Each call samples a longer prefix of the same assisted history. The
    only flips are high admissions to a verified low pin. The host never
    uses the predicted signal to decide which bits get copied.
    """
    from collections import deque

    program = tuple(program)
    pending = deque(initial)
    if not program or not pending or any(b not in (0, 1) for b in pending):
        raise ValueError("expected a program and nonempty binary input")
    groups = len(program[0].queries)+6
    if any(len(s.queries)+6 != groups or any(v >= 2 for v in s.update) for s in program):
        raise ValueError("need uniform slots that clear the front bit")
    first, text = prefix(program, backend)
    row = Row(text, first)
    history, flips = [], []
    phase = 0
    for j, slot in enumerate(program):
        b = pending.popleft()
        t, x = 195*groups*j, -90*groups*j-1
        if b:
            flips.append((t, x))
        points = [(t, x, 4)]
        points.extend((t+195*k+39*i+8, x-90*k-18*i, 1)
                      for k in range(groups) for i in (2, 4))
        points.append((t+195*groups, x-90*groups, 4))
        _, raw = sample(row, points, backend, flips=flips)
        # orbit_fast samples before applying each intervention.
        if raw[0][::3] != f"0{phase}":
            raise AssertionError(("before", j, raw[0], phase))
        reports, sends = "".join(raw[1:-1:2]), "".join(raw[2:-1:2])
        pending.extend(map(int, sends))
        history.append(Contact(b, phase, reports, sends))
        expected = "00"+"".join(str(int(b and phase == r)) for r in slot.queries)+"0000"
        if sends != expected or reports != str(int(slot.report and b and not phase))+"0"*(groups-1):
            raise AssertionError(("lamps", j, reports, sends))
        phase = slot.update[2*b+phase]
        if raw[-1][::3] != f"0{phase}":
            raise AssertionError(("after", j, raw[-1], phase))
    return history
