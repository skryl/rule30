"""At each contact choose one later contact from the date and one raw bit.

The exact clock, a timer and unbounded arithmetic are external to Rule 30.
Only the harness keeps track of position. It skips periods after checking
the whole clipped row, for both ordinary and edited spacetime.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer, Orbit
from research.double_relay_bobbin_track.retry_rail_seek.double_relay_bobbin_track_retry_rail_seek import Receiver, Report
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Action:
    date: int
    hold: bool
    report: Report | None


def bits(t):
    if t < 0:
        raise ValueError("negative tick")
    return max(0, t.bit_length()-1)//2


def code(reader, bit):
    tag = 0 if reader.pending is None else 1+reader.pending
    return 6*reader.value + 2*tag + bit


def read(program, t):
    """Temporary arithmetic for a single contact."""
    m = bits(t)
    field = (t >> m) % (1 << m)
    value, tail = divmod(field, 6)
    tag, saved = divmod(tail, 2)
    return Receiver(program, value, tag-1 if tag else None), saved


def schedule(reader, previous):
    a, b = reader.offsets()
    m = max(bits(previous)+1, (6*reader.value + 5 + 4*(b-a)).bit_length())
    return a + ((code(reader, 0) + (1 << m)) << m)


def initial(program):
    return schedule(Receiver(program), 0)


def react(program, t, bit):
    """Pure controller. Its only arguments besides the program are t and bit."""
    if bit not in (0, 1):
        raise ValueError("expected one raw bit")
    reader, saved = read(program, t)
    if t and (t.bit_length()-1) % 2:
        result = reader.push(saved, bit)
        return Action(schedule(reader, t), True, result)
    m = bits(t)
    _, b = reader.offsets()
    date = b + ((code(reader, bit) + (2 << m)) << m)
    return Action(date, False, None)


@dataclass(frozen=True)
class Event:
    date: int
    site: int
    bit: int
    action: Action


def scan(program, measure):
    """The site and period hint go only to the physical row simulator."""
    t = site = initial(program)
    while True:
        rank = read(program, t)[0].rank()
        bit = measure(t, site, rank)
        a = react(program, t, bit)
        yield Event(t, site, bit, a)
        site += a.date-t-int(a.hold)
        t = a.date


def replay(program, row, commands, *, flip=None):
    """Observe a Queue row up to the requested number of reported commands."""
    if commands < 0:
        raise ValueError("negative command count")
    orbit = Orbit(row, Observer(program), flip)
    stream = scan(program, orbit.at)
    events = []
    while commands:
        event = next(stream)
        events.append(event)
        commands -= event.action.report is not None
    return events


if __name__ == "__main__":
    p = Program(("0",))
    x = encode(p, "1")
    for edit in (None, (15936, 15899)):
        print("edit", edit)
        log = replay(p, x, 3, flip=edit)
        for a, b in zip(log[::2], log[1::2]):
            if a.bit != b.bit:
                r = b.action.report
                print("ray", a.date-a.site, "first", a.date, "second", b.date,
                      "bits", a.bit, b.bit, "store" if r is None else r.answer or "empty")
