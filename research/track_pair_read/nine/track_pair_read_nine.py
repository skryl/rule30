"""A one-bit moving receiver for 001, three or more zeros, then 100.

Keep the fixed table in the address calculation. The binary reader is the
same nine-state machine for both universal compilers.
"""

from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_flag.walk.track_flag_walk import date, offer
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_pair_read.single.track_pair_read_single import opening, reduced_row, span, trial


def ray_at(period, e, j, enabled=True):
    """Moving offset at T+j. The extra pauses are a whole block apart."""
    m = span(period, e)
    pauses = int(enabled and j >= -3)
    if j > m:
        pauses += 1+(((j-m-1)//period) >> (16*(e+1)))
    jump = 2*(span(period, e+1)-m)
    return 1-2*m-min(jump, pauses)


def address(program, tick):
    if tick < 0:
        raise ValueError("negative tick")
    c = clock(program)
    e = max(0, ((tick//c.period).bit_length()-1)//16-1)
    o = offer(c, e)
    return tick+ray_at(c.period, e, tick-date(c, e, o), o is not None)


LOW = (1, 2, 2, 4, 5, 6, 6, 8, 5)
HIGH = (0, 0, 3, 0, 0, 3, 7, 0, 0)


@dataclass
class Reader:
    """On a low in state eight, emit one report. No external state."""
    state: int = 0

    def read(self, bit):
        if bit not in (0, 1):
            raise ValueError("expected one bit")
        hit = not bit and self.state == 8
        self.state = (HIGH if bit else LOW)[self.state]
        return hit

    def silence(self, count):
        """After five consecutive lows every remaining transition is idle."""
        if count < 0:
            raise ValueError("negative length")
        return tuple(i for i in range(min(5, count)) if self.read(0))


def replay(program, word, label, backend="auto", *, epoch=None):
    """Evolve every tick of a small relative trial from T-4 to F+1."""
    e, m, delta = trial(program, word, label, epoch=epoch)
    q = panel(program)
    row = reduced_row(q, -5-2*m, delta, backend)
    windows = ((j+4, j+4+ray_at(q.P, e, j), 1) for j in range(-4, m+2))
    name, views = sample(row, windows, backend)
    reader = Reader()
    hits = tuple(j for j, b in enumerate(views, -4) if reader.read(int(b)))
    return name, "".join(views), hits


def compressed(program, word, label, *, epoch=None):
    """Use the three-step inverse and the proved western edge on a match."""
    e, m, delta = trial(program, word, label, epoch=epoch)
    if delta:
        raise ValueError("expected a zero phase residue")
    q = panel(program)
    if not q.header.startswith("101"):
        raise ValueError("the closing lemma requires header prefix 101")
    first = opening(q.header, ray_at(q.P, e, -4))
    reader = Reader()
    hits = [j for j, b in enumerate(first, -4) if reader.read(int(b))]
    hits.extend(reader.silence(m-1))
    hits.extend(j for j, b in enumerate("100", m-1) if reader.read(int(b)))
    return (first, m-1, "100"), tuple(hits)


if __name__ == "__main__":
    p = Program(("0",))
    for w in ("0", "1"):
        name, data, reports = replay(p, w, "10")
        print(w, name, len(data), data.count("1"), reports, flush=True)
    print("generated", compressed(p, "1", "110"))
