"""Clock a two-counter observer with occurrences on live Rule 30 taps.

Each clock latches its anchor symbol and toggles a chain of binary
dividers only on subsequent observations of that symbol. The replay
batches the physical samples with bounded-size column masks.
"""

from argparse import ArgumentParser
from dataclasses import dataclass, field
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, bits
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after, capture
from research.two_six.valve_loader.two_six_valve_loader import compile_row, receive
from research.two_six.valve_pipe.two_six_valve_pipe import CHUNK, Unit, columns, command, snapshot
from research.two_six.valve_track.two_six_valve_track import dispatch, header, trace


def tick(latches, event):
    """Scalar one-bit dividers. Call once per physical observation."""
    out = []
    for bit in latches:
        out.append(bit ^ event)
        event &= bit
    return tuple(out), event


def select(mask, k):
    """One-based position of the k-th set bit of a positive event mask."""
    if not 0 < k <= mask.bit_count():
        raise ValueError("event outside this block")
    lo = 0
    hi = mask.bit_length()
    while lo+1 < hi:
        mid = (lo+hi)//2
        if (mask & ((1 << mid)-1)).bit_count() < k:
            lo = mid
        else:
            hi = mid
    return hi


@dataclass
class Divider:
    site: int
    level: int
    anchor: int
    state: int = 0

    def __post_init__(self):
        if self.level < 0 or self.anchor not in (0, 1):
            raise ValueError("invalid clock")

    @property
    def mask(self):
        return (1 << self.level)-1

    def events(self, cols, size):
        v = cols[self.site] >> 1
        return (v if self.anchor else ~v) & ((1 << size)-1)

    def first(self, cols, size):
        """Look for a carry in the chunk, without changing any latch."""
        active = self.events(cols, size)
        needed = self.mask+1-self.state
        return select(active, needed) if active.bit_count() >= needed else None

    def advance(self, cols, size):
        """Feed one through size, returning the carry on the final sample."""
        if size <= 0:
            raise ValueError("empty observation block")
        active = self.events(cols, size)
        self.state = (self.state+active.bit_count()) & self.mask
        return self.state == 0 and active.bit_length() == size


def travel(row, primary, duration):
    """Advance a physical travel or setup interval with the clock running."""
    if duration < 0:
        raise ValueError("negative travel time")
    carry = None
    while duration:
        n = min(duration, CHUNK)
        cols = columns(row, n+1)
        carry = primary is None or primary.advance(cols, n)
        row = snapshot(cols, n)
        duration -= n
    return row, carry


def wait(row, detector, primary=None):
    """Wait for a physical event while updating an optional second clock."""
    elapsed = 0
    while True:
        cols = columns(row, CHUNK+1)
        first = detector.first(cols, CHUNK)
        n = first or CHUNK
        hit = detector.advance(cols, n)
        carry = primary is None or primary.advance(cols, n)
        row = snapshot(cols, n)
        elapsed += n
        if first:
            if not hit:
                raise AssertionError("missed observed carry")
            return row, elapsed, carry


def warm(row, width, primary, sites):
    if not width:
        return row, 0, True
    if width == 1:
        final, carry = travel(row, primary, 1)
        return final, 1, carry
    j = sites[width-2]
    return wait(row, Divider(j, width-2, row.read(j)), primary)


def lanes(sites, base, alarm):
    """Keep shared timing sites on their previous physical paths."""
    depth = len(sites)
    timing = tuple(sites[q+8*((depth-1-q)//8)] if q < depth else sites[0]
                   for q in range(8))
    operands = tuple(sites[min(depth-1, base+j)] for j in range(6))
    return timing+operands+(sites[min(depth-1, alarm)],)


class Port(NamedTuple):
    row: Reply
    taps: tuple
    width: int
    now: int

    @property
    def accepted(self):
        return self.now


class Job(NamedTuple):
    release: int
    positions: tuple
    launch: int
    accepted: int
    protected: int


@dataclass
class Reader:
    row: Reply
    limit: int = DEFAULT_RAYS
    sites: tuple = ()
    now: int = 0
    probes: int = 0
    dest: tuple = (0, 0)
    jobs: list = field(default_factory=list)

    def discover(self):
        i = len(self.sites)
        _room(i+1, self.limit)
        origin = self.sites[-1] if i else 0
        j = origin+1
        clock = Divider(origin, i-1, self.row.read(origin)) if i else None
        while True:
            old = self.row.read(j)
            if clock is None:
                self.row = after(self.row, 1)
                self.now += 1
            else:
                self.row, delay, _ = wait(self.row, clock)
                self.now += delay
            self.probes += 1
            if self.row.read(j) != old:
                self.row = after(self.row, j-origin)
                self.now += j-origin
                self.sites += (j,)
                return j
            j += 1

    def move(self, u, target, inc, base, alarm, lag=0):
        if not 0 <= inc <= len(target) <= 6 or not target:
            raise ValueError("invalid target width")
        i = u.width
        n = i+len(target)
        _room(n, self.limit)
        while len(self.sites) < n:
            self.discover()
        if len(self.sites) != n:
            raise ValueError("sensor requests must advance")

        old = self.jobs[-1].positions if self.jobs else (0,)*15
        points = lanes(self.sites, base, alarm)
        distance = self.sites[-1]+2
        if any(not 0 <= y-x <= distance for x, y in zip(old, points)):
            raise AssertionError("unreachable destination")
        for j in range(max(0, i-2), i):
            if old[j % 8] != self.sites[j] or points[j % 8] != self.sites[j]:
                raise AssertionError("timing site changed during the request")

        primary = None
        if i:
            site = self.sites[i-1]
            primary = Divider(site, i-1, u.row.read(site))
        row, dt, _ = warm(u.row, i, primary, self.sites)
        release = max(u.now+lag+3, self.now, u.now+dt)
        t = release+distance
        row, _ = travel(row, primary, t-u.now-dt)
        row, dt, hit = warm(row, i, primary, self.sites)
        t += dt
        launch = t
        while True:
            if hit and tuple(row.read(j) for j in self.sites[i:]) == target:
                break
            if primary is None:
                row, dt = after(row, 1), 1
            else:
                row, dt, _ = wait(row, primary)
            t += dt
            hit = True
        self.jobs.append(Job(release, points, launch, t, i))
        return Port(row, self.sites, i+inc, t)

    def write(self, port, d, probe=None, lag=0, dest=None):
        if not 0 <= d < 7:
            raise ValueError("sentinel cannot be written as data")
        if dest is None:
            dest = self.dest
        out = self.move(port, bits((d, 7)), 3, *dest, lag)
        self.dest = dest
        return out, None if probe is None else probe(trace(out))

    def digit(self, port, mode, a, b, c, probe, dest):
        latch, reply = capture(port.row, port.width, mode, a, b, c)
        return self.write(port, latch.digit(reply), probe, latch.elapsed, dest)


def boot(row, max_rays=DEFAULT_RAYS):
    data = receive(row)
    _room(len(data.key), max_rays)
    track = Reader(row, max_rays)
    u = Port(after(row, len(data.key)), (), 0, len(data.key))
    for bit in data.key[:-3]:
        u = track.move(u, (bit,), 1, 0, 0)
    first = data.pc+1
    offset = len(data.table)*(2+2*len(data.table))
    track.dest = offset+3*first, offset
    u = track.move(u, data.key[-3:], 0, *track.dest)
    choice = command(trace(u), data.table, data.pc, track.dest[0])
    return track, Unit(u, data.table, data.pc, first, data.digits, choice, None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    program = (("halt",),) if args.halt else (("incX", 0),)
    track, u = boot(compile_row(program, State(0, 0, 0), args.cells), args.max_rays)
    print("boot", u.port.now, "command", u.command)
    if args.finish:
        out = dispatch(track, u)
        port, alarm = out.port, out.alarm
        print("next command", out.command, "digits", out.digits)
    else:
        port, (_, alarm) = header(track, u)
    print("taps", len(track.sites), "candidates", track.probes, "accepted", port.now,
          "primary latches", max(0, port.width-1), "alarm", alarm)


if __name__ == "__main__":
    main()
