"""A fixed detector driven by the final live Y-zero marker."""

import argparse
from dataclasses import dataclass, replace

from research.compass_growth.counter_stop.compass_growth_counter_stop import (
    LEFT, PATTERN, Board as Transfer, Config, edit, read, step,
)
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def guard(length, ticks, bit, tilt):
    """Number cells by positive distance below the moving auxiliary.

    Invert the lower cells only. Index zero of the destination is never
    read, so this procedure needs no completed write or future row.
    """
    u = [None] + [48 >> (7-i) & 1 if i <= 7 else PATTERN >> ((25-i) % 143) & 1
                  for i in range(1, length+1)]
    for k in range(ticks):
        v = [bit, u[1] ^ (bit | (tilt if k == 0 else 0))]
        for i in range(2, length+1):
            v.append(u[i] ^ (v[-1] | v[-2]))
        u = v
    return "".join(map(str, u[:0:-1]))


class Board(Transfer):
    @property
    def lag(self):
        return (-self.aux-1)//2-self.finish+1

    @property
    def delay(self):
        return 2*self.y+self.lag

    @property
    def terminal(self):
        return 13+104*self.delay

    @property
    def alarm(self):
        return self.delay+2*self.terminal

    @property
    def pivot(self):
        return self.terminal-self.delay

    @property
    def epoch(self):
        return super().epoch+2*self.p

    @property
    def contact(self):
        return self.pivot+2*self.y-self.aux-2*self.finish

    def encode(self):
        """Stitch the lower guard and the initial moving suffix at tick zero."""
        depth = -self.aux
        word = evolve(1 << depth, self.epoch)
        payload = f"{word:0{depth+1}b}"[::-1]
        lower = guard(self.pivot-6, self.delay, word & 1, depth % 2)
        return Row(lower+payload+"0", 6, LEFT)


@dataclass(frozen=True)
class Replay:
    backend: str
    events: tuple
    ticks: int
    first: int | None
    halt: int | None
    received: int
    reversed_first: int | None
    erased_first: int | None


def hit(windows, samples):
    return next((t for (t, _, _), word in zip(windows, samples) if word == "0011"), None)


def erased(d, snapshot, backend):
    """Delete both live marker copies on a positive run, then evolve again.

    The input snapshot includes the complete cone of every detector
    and shield window used here. Its artificial exteriors are never read.
    """
    if not snapshot[d.contact] or not snapshot[d.contact+1]:
        raise AssertionError("missing two-cell marker")
    z = edit(edit(snapshot, d.contact), d.contact+1)
    r = d.pivot+2*d.y-d.aux+d.ray
    if z[r+2] or not snapshot[r+2]:
        raise AssertionError("marker is not the Y test flag")
    detector = [(t, -2, 4) for t in range(d.alarm-2*d.y+1)]
    probes = [(1, r+1, 1), (d.lag, d.terminal-7, 8)]
    windows = sorted(probes+detector)
    _, raw = sample(z, windows, backend)
    cells = dict(zip(windows, raw))
    if cells[probes[0]] != "0" or cells[probes[1]] != "00001101":
        raise AssertionError("erasure did not cancel both physical writes")
    first = hit(detector, map(cells.get, detector))
    if first is not None:
        raise AssertionError(("early detector after erasure", first))
    return first


def replay(x, y, rounds=1, backend="auto"):
    """One unedited orbit, plus separate interventions for diagnostics.

    Rounds count the additional X and Y transfers to check on even inputs.
    A count of zero checks just the first transfer and continuous detector.
    """
    if rounds < 0:
        raise ValueError("negative round count")
    d = Board(x, y)
    seed = d.encode()
    jobs = list(range(2*y+1))
    for j in range(rounds):
        for k in (4*j+1, 4*j+4):
            start = k*d.p-2*x
            jobs.extend(range(start, start+2*d.track.n+1))
    last = max(jobs[-1]+1, d.alarm)
    detector = [(t, -2, 4) for t in range(last+1)]
    probes = {t: (t, t+d.pivot, 1-d.aux) for tick in jobs for t in (tick, tick+1)}
    socket = (d.delay, d.terminal-7, 8)
    span = d.alarm-2*y
    snapshot = (2*y, -2-span, 4+2*span)
    windows = sorted(detector+list(probes.values())+[socket, snapshot])
    used, raw = sample(seed, windows, backend)
    cells = dict(zip(windows, raw))
    first = hit(detector, map(cells.get, detector))
    c = Config("testY0", x, y)
    events = []
    expected = 0
    for t in jobs:
        if t != expected:
            raise AssertionError(("delay", expected, t))
        a, b = (Row(cells[probes[i]], d.aux) for i in (t, t+1))
        # Invert only the logical auxiliary reading in Stop's decoder.
        event = read(d, t, edit(a, d.aux), edit(b, d.aux))
        e = replace(event, aux=a[d.aux])
        if e.config != c or e.exit != (step(c).pc == "stop"):
            raise AssertionError(("source", c, e))
        events.append(e)
        c = step(c)
        expected = t+e.delay
        if c.pc == "stop":
            break
    halt = expected if c.pc == "stop" else None
    if first != (d.alarm if halt else None) or halt and halt != 2*y+1:
        raise AssertionError(("continuous detector", halt, first))
    final = events[2*y]
    if not final.flag or final.old or not final.written:
        raise AssertionError(("Y zero", final))
    received = int(cells[socket][-1])
    if cells[socket][:7] != "0000110" or received == final.aux:
        raise AssertionError(("completed write", final, cells[socket]))
    # One independent run with only the newly written bit toggled.
    check = detector[:d.alarm+1]
    _, words = sample(seed, check, backend, flip=(d.delay, d.terminal))
    other = hit(check, words)
    if other != (None if halt else d.alarm):
        raise AssertionError(("reversed receiver", other))
    # On halting inputs the earlier marker intervention suppresses the event.
    after = erased(d, Row(cells[snapshot], snapshot[1]), backend) if halt else None
    return Replay(used, tuple(events), last+1, first, halt, received, other, after)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--backend", choices=("auto", "python", "scalar", "avx2", "avx512"),
                        default="auto")
    args = parser.parse_args()
    a = replay(args.x, args.y, args.rounds, args.backend)
    d = Board(args.x, args.y)
    print(a.backend, "halt", a.halt, "first detector hit", a.first,
          "ticks checked", a.ticks)
    print("Y-zero marker at", (2*d.y, d.contact), "receiver at", (d.delay, d.terminal),
          "value", a.received, "first hit if reversed", a.reversed_first)
    if a.halt:
        print("first hit if marker erased through tick", d.alarm, a.erased_first)
    print("    tick       PC     X     Y  dir  aux  flag  write  delay")
    for event in a.events:
        c = event.config
        print(f"{event.tick:8d} {c.pc:>8} {c.x:5d} {c.y:5d} {event.old:4d} {event.aux:4d}"
              f" {event.flag:5d} {event.written:6d} {event.delay:6d}")
