"""Exercise Order with an external queue of lamp dates and variable service times."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.penta.counter.penta_counter import TRANSFER, encode
from research.penta.pitch.penta_pitch import Pitch
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD
from research.penta_toll.station.penta_toll_station import ADDR
from research.penta_toll.station_coupled.penta_toll_station_coupled import bulb
from research.penta.triad.penta_triad import alert, base, toggle


class Event(NamedTuple):
    slot: int
    source: int | None
    token: object
    q: bool
    sent: tuple
    alarm: int | None
    pending: int


def target(machine, slot, residue, wait, offset):
    """Choose an alias in one of five consecutive slots for this label."""
    if wait < 0 or offset not in range(5):
        raise ValueError("expected nonnegative wait and alias from zero to four")
    after = slot+1+wait
    return after + (residue-residue % 5+offset-after) % machine.R


def service(m, pc, x, y, steps, *, pacing=None):
    """Only the external queue schedules pickups. Empty slots leave the carry alone."""
    q, slot = False, 0
    pending = deque((None, m.pos[a]) for a in base(encode(pc, x, y)))
    for i in range(steps):
        source, residue = pending.popleft()
        wait, offset = (0, 0) if pacing is None else pacing(i)
        slot = target(m, slot, residue, wait, offset)
        a = m.tokens[(slot % m.R)//5]
        if source is not None:
            assert source < m.D*slot
            assert PERIOD*source+8 < PERIOD*m.D*slot-344
            assert a == m.label[source % m.R]
        index = 2*int(q)+1
        start = m.D*slot
        alarm = PERIOD*start+ANCHOR if alert(m.p, a) and ADDR["report"][index] == 2 else None
        out = []
        for h in m.mask[a]:
            mode = {2: "high", 4: "low"}[h % 5]
            if bulb(mode, index):
                out.append(start+h)
                pending.append((start+h, (start+h) % m.R))
        q ^= toggle(m.p, a)
        yield Event(slot, source, a, q, tuple(out), alarm, len(pending))


def irregular(i):
    return i*i+101*i+29, (i+3) % 5


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=1)
    parser.add_argument("--steps", type=int, default=125)
    args = parser.parse_args()
    machine = Pitch(TRANSFER)
    for name, pace in [("first fit", None), ("irregular", irregular)]:
        events = list(service(machine, 0, args.x, 0, args.steps, pacing=pace))
        hits = [(i, e.alarm) for i, e in enumerate(events) if e.alarm is not None]
        print(name, "visits", len(events), "last slot", events[-1].slot,
              "reports", len(hits), "first (visit, tick)", hits[0] if hits else None)
