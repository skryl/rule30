"""A Y-to-X wire and register archive on an unmodified Rule 30 orbit.

A carry compares the earlier Y-positive bit to a later X-zero bit.
Then simultaneous raw equalities copy the rest of the earlier digit
word. No source digit or expected decision is supplied to the transfer.
The default executable exercises the physical port on a short fixture.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, bits
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_dual.two_six_valve_dual import SYMBOL, Reader, Unit, boot, command, compile_row, dispatch
from research.two_six.valve_learn.two_six_valve_learn import Divider, Job, Port, lanes, travel, wait, warm
from research.two_six.valve_loader.two_six_valve_loader import patch
from research.two_six.valve_track.two_six_valve_track import trace


TABLE = (("incX", 1), ("decX", 3, 2), ("decY", 0, 3), ("halt",))


class Flight(NamedTuple):
    row: Reply
    ticks: int
    carries: int


def receive(port, receiver, source):
    """On a positive clock pulse compare two simultaneous raw taps."""
    if not 0 <= source < receiver < port.width:
        raise ValueError("the source must precede the receiver")
    taps = port.taps
    row = port.row
    site = taps[receiver-1]
    clock = Divider(site, receiver-1, row.read(site))
    ticks = carries = 0
    while True:
        row, dt, _ = wait(row, clock)
        ticks += dt
        carries += 1
        if row.read(taps[receiver]) == row.read(taps[source]):
            return Flight(row, ticks, carries)


def matches(row, taps, width, source, skip):
    """Compare with the current source sites, then require three high sentinel bits."""
    for j in range(3-skip):
        if row.read(taps[width+j]) != row.read(taps[source+skip+j]):
            return False
    return all(row.read(taps[width+j]) for j in range(3-skip, 6-skip))


class Copier(Reader):
    def mirror(self, u, source, skip):
        i = u.width
        if not 0 <= skip <= 3 or source < 0 or source+3 > i:
            raise ValueError("invalid archive interval")
        n = i+6-skip
        _room(n, self.limit)
        while len(self.sites) < n:
            self.discover()
        if len(self.sites) != n or self.sites[:i] != u.taps[:i]:
            raise AssertionError("ray mismatch")
        site = self.sites[i-1]
        clock = Divider(site, i-1, u.row.read(site))
        row, dt, _ = warm(u.row, i, clock, self.sites)
        release = max(u.now+3, self.now, u.now+dt)
        t = release+self.sites[-1]+2
        row, _ = travel(row, clock, t-u.now-dt)
        row, dt, hit = warm(row, i, clock, self.sites)
        t += dt
        launch = t
        while not (hit and matches(row, self.sites, i, source, skip)):
            row, dt, _ = wait(row, clock)
            hit = True
            t += dt
        self.jobs.append(Job(release, lanes(self.sites, *self.dest), launch, t, i))
        return Port(row, self.sites, i+3-skip, t)


class Transfer(NamedTuple):
    flight: Flight
    reader: Copier
    port: Port


def transfer(v, source, count, dest, max_rays=DEFAULT_RAYS, alarm=0):
    """Use the earlier Y wire to deliver the later X wire, then mirror all other bits."""
    if count < 1 or source+3*count > dest:
        raise ValueError("overlapping records")
    _room(dest+3*(count+1), max_rays)
    flight = receive(v, dest, source+2)
    reader = Copier(flight.row, max_rays)
    reader.dest = dest, alarm
    port = Port(flight.row, v.taps[:dest+1], dest+1, 0)
    port = reader.mirror(port, source, 1)
    for j in range(1, count):
        port = reader.mirror(port, source+3*j, 0)
    return Transfer(flight, reader, port)


def countdown(row, max_rays=DEFAULT_RAYS):
    """Full four-label protocol. Physical resource requirements grow rapidly."""
    reader, u = boot(row, max_rays)
    if u.table != TABLE:
        raise ValueError("expected the countdown program")
    origin = 0
    while True:
        v = dispatch(reader, u)
        source = u.offset+3*u.first
        dest = v.offset+3*v.first
        alarm = v.offset+3*(v.first-len(TABLE)-1)
        e = transfer(v.port, source, u.digits, dest, max_rays, alarm)
        reader = e.reader
        origin += v.port.now+e.flight.ticks
        tr = trace(e.port)
        q = Unit(e.port, TABLE, v.pc, v.first, u.digits, command(tr, TABLE, v.pc, dest),
                 tr.raw(alarm))
        w = dispatch(reader, q)
        yield origin+w.port.now, w.alarm
        if w.alarm:
            return
        u = dispatch(reader, w)


def fixture(y, max_rays=DEFAULT_RAYS, cells=96):
    """A short archived source plus the real incoming INCX digit, with no control ROM."""
    _, ds = initial(TABLE, State(0, 0, y))
    while len(ds) > 1 and not ds[-1]:
        ds = ds[:-1]
    src = 8
    key = (0,)*src+bits(tuple(SYMBOL[d] for d in ds)+(7,))
    dest = src+3*len(ds)
    _room(dest+3*(len(ds)+1), max_rays)
    row = patch(key, cells)
    reader = Reader(row, max_rays)
    port = Port(after(row, len(key)), (), 0, len(key))
    for bit in key[:-3]:
        port = reader.move(port, (bit,), 1, 0, 0)
    reader.dest = src, 0
    port = reader.move(port, key[-3:], 0, *reader.dest)
    tr = trace(port)
    b = tr.letter(src)
    c = tr.letter(src+3) if len(ds) > 1 else SYMBOL[0]
    v, _ = reader.digit(port, "twice", SYMBOL[0], b, c, None, (dest, 0))
    return src, dest, port, v


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    if args.full:
        row = compile_row(TABLE, State(0, 0, args.y), args.cells)
        for t, b in countdown(row, args.max_rays):
            print("alarm", b, "at", t)
        return
    src, dest, u, v = fixture(args.y, args.max_rays, args.cells)
    count = (dest-src)//3
    e = transfer(v, src, count, dest, args.max_rays)
    tr = trace(e.port)
    print("port test", "source", u.now, "INCX", v.now, "flight", e.flight.ticks,
          "carries", e.flight.carries)
    print("Y positive", trace(u).raw(src+2), "X zero before", trace(v).raw(dest),
          "X zero after", tr.raw(dest), "arrival", v.now+e.flight.ticks+e.port.now)
    print("symbols", tuple(tr.letter(dest+3*j) for j in range(count)),
          "command", command(tr, TABLE, 1, dest))


if __name__ == "__main__":
    main()
