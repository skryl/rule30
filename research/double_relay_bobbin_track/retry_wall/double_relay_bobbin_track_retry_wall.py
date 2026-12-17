"""A moving Rule 30 reader that encodes its data in chosen hold dates.

The controller receives the wall clock and pending trit at a hold.
Its only observations are two raw bits. The external replay harness
measures them at the site reached by unit-speed movement between holds.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer, Orbit
from research.double_relay_bobbin_track.retry_rail_seek.double_relay_bobbin_track_retry_rail_seek import Receiver, Report
from research.double_relay_bobbin_track.retry_sparse_single.double_relay_bobbin_track_retry_sparse_single import address
from research.general.rule30.rule30 import Program


class Controller:
    """Fixed program constants only. All dynamic arithmetic is temporary."""

    __slots__ = ("program", "period", "largest")

    def __init__(self, program):
        self.program = program
        self.period = Board(0, header(program)).P
        self.largest = max(map(len, program.rules))

    def extent(self, t):
        n, _ = address(t)
        return 1 << (3*n*(1+self.largest)+6)

    def recover(self, now):
        """The low strobe digits at the present hold."""
        if now < 0 or now % self.period:
            raise ValueError("not a strobe date")
        t = now//self.period
        return t % self.extent(t)

    def appointments(self, now, pending):
        old = Receiver(self.program, self.recover(now), pending)
        t = now//self.period
        size = self.extent(t)
        reserve = self.period*size*(1+t//size)
        a, b = old.offsets()
        return reserve+a, reserve+b

    def decide(self, now, pending, x, y):
        old = Receiver(self.program, self.recover(now), pending)
        report = old.push(x, y)
        t = now//self.period
        size = self.extent(old.value)
        nxt = old.value + size*((t+2*self.extent(t))//size+1)
        return report, self.period*nxt, old.pending


@dataclass(frozen=True)
class Event:
    start: int
    pending: int | None
    rank: int
    ticks: tuple[int, int]
    sites: tuple[int, int]
    bits: tuple[int, int]
    report: Report | None
    next_hold: int
    next_pending: int | None


def scan(program, measure):
    """The outer harness tracks physical position and logs the read dates."""
    controller = Controller(program)
    now, pending = 0, None
    k = 0
    while True:
        ticks = controller.appointments(now, pending)
        sites = tuple(t-k for t in ticks)
        # Rank only selects a proposed recurrence for the row simulator.
        rank = 3*address(now//controller.period)[0]+(1 if pending is None else 2)
        bits = tuple(measure(t, s, rank) for t, s in zip(ticks, sites))
        report, later, slot = controller.decide(now, pending, *bits)
        yield Event(now, pending, rank, ticks, sites, bits, report, later, slot)
        now, pending = later, slot
        k += 1


def replay(program, row, commands, *, flip=None):
    if commands < 0:
        raise ValueError("negative command count")
    orbit = Orbit(row, Observer(program), flip)
    source = scan(program, orbit.at)
    events = []
    while commands:
        event = next(source)
        events.append(event)
        commands -= event.report is not None
    return events


if __name__ == "__main__":
    p = Program(("0",))
    row = encode(p, "1")
    for change in (None, (15936, 15899)):
        print("edit", change)
        for k, event in enumerate(replay(p, row, 3, flip=change)):
            if event.bits[0] != event.bits[1]:
                result = event.report
                print("ray", k, "start", event.start, "ticks", event.ticks, "bits", event.bits,
                      "store" if result is None else result.answer or "empty",
                      "next", event.next_hold)
