"""Two-counter observer with unit-speed probes and one-tap phase detection.

The trailing comparator identifies the phase from one observed word.
Probe motion, comparisons and storage are external. Each stored word
has exponential length in the number of protected bits.
"""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass, field
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, bits
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after, capture
from research.two_six.valve_loader.two_six_valve_loader import compile_row, receive
from research.two_six.valve_pipe.two_six_valve_pipe import CHUNK, Trace, Unit, columns, command, snapshot
from research.two_six.valve_scout.two_six_valve_scout import header as write_header


FLIP = bytes.maketrans(b"01", b"10")


class Detector:
    """Scalar detector. Query the current tick before feeding its new bit."""

    def __init__(self, reference):
        self.needle = reference.translate(FLIP)
        self.tail = deque(maxlen=len(reference))

    def tick(self, sample):
        hit = bytes(self.tail) == self.needle
        self.tail.append(48+sample)
        return hit


def stream(row, sites, n):
    """Read actual time columns in blocks and retain block boundary rows."""
    for j in sites:
        row.read(j)
    if n < 0:
        raise ValueError("negative stream length")
    data = [bytearray() for _ in sites]
    starts = []
    while n:
        steps = min(CHUNK, n)
        starts.append(row)
        cols = columns(row, steps+1)
        mask = (1 << steps)-1
        for series, j in zip(data, sites):
            series.extend(format(cols[j] & mask, f"0{steps}b")[::-1].encode())
        row = snapshot(cols, steps)
        n -= steps
    return row, data, starts


def find(row, site, needle, past, later, candidate=None):
    """Locate a trailing word. No period or anticipated arrival tick is used."""
    size = len(needle)
    if len(past) != size:
        raise ValueError("wrong trailing-window length")
    if not size:
        sites = () if candidate is None else (candidate,)
        final, data, _ = stream(row, sites, int(later))
        return final, int(later), data[0] if data else bytearray()
    sites = (site,) if candidate is None else (site, candidate)
    elapsed = 0
    observed = bytearray()
    while True:
        row, data, starts = stream(row, sites, size)
        k = (past+data[0]).find(needle, int(later))
        if k >= 0:
            if candidate is not None:
                observed.extend(memoryview(data[1])[:k])
            if k < size:
                row = after(starts[k//CHUNK], k % CHUNK)
            return row, elapsed+k, observed
        if candidate is not None:
            observed.extend(data[1])
        elapsed += size
        past = data[0]
        later = True


class Port(NamedTuple):
    row: Reply
    taps: tuple
    width: int
    ref: bytes
    now: int

    @property
    def accepted(self):
        return self.now


class Reservation(NamedTuple):
    release: int
    positions: tuple
    launch: int
    accepted: int
    finish: int


@dataclass
class Track:
    row: Reply
    limit: int = DEFAULT_RAYS
    sites: tuple = ()
    needle: bytes = b""
    now: int = 0
    probes: int = 0
    catchup: int = 0
    jobs: list = field(default_factory=list)
    dest: tuple = (0, 0)

    def discover(self):
        """Use the latest pulse interval for the new template length."""
        _room(len(self.sites)+1, self.limit)
        origin = self.sites[-1] if self.sites else 0
        j = origin+1
        while True:
            previous = self.row.read(j)
            self.row, delay, observed = find(
                self.row, origin, self.needle, self.needle, True, j)
            self.now += delay
            self.probes += 1
            if self.row.read(j) != previous:
                travel = j-origin
                self.row, extra, _ = stream(self.row, (j,), travel)
                self.now += travel
                self.catchup += travel
                observed.extend(extra[0])
                # The next detector tests equality with this trailing word.
                self.needle = bytes(memoryview(observed)[-delay:])
                self.sites += (j,)
                return j
            j += 1

    def locate(self, n):
        _room(n, self.limit)
        while len(self.sites) < n:
            self.discover()
        if n != len(self.sites):
            raise ValueError("sensor requests must advance")

    def move(self, u, target, inc, base, alarm, lag=0):
        """Check a target only at phase hits, then record the new forward word."""
        if not 0 <= inc <= len(target) <= 6 or not target:
            raise ValueError("invalid target width")
        i = u.width
        n = i+len(target)
        self.locate(n)
        # The fixed fleet starts at the marker. Positions increase to the west.
        positions = tuple(self.sites[max(0, n+j-7)] for j in range(7))
        positions += tuple(self.sites[min(n-1, base+j)] for j in range(6))
        positions += (self.sites[min(n-1, alarm)],)
        old = self.jobs[-1].positions if self.jobs else (0,)*14
        travel = self.sites[-1]+2
        release = max(u.now+lag+3, self.now, u.now+len(u.ref))
        if self.jobs and self.jobs[-1].finish > release:
            raise AssertionError("a previous recording is still active")
        if any(not 0 <= y-x <= travel for x, y in zip(old, positions)):
            raise AssertionError("unreachable sensor destination")
        t = release+travel
        if self.now >= u.now:
            row, _, _ = stream(self.row, (), t-self.now)
        else:
            row, _, _ = stream(u.row, (), t-u.now)
        site = self.sites[max(i-1, 0)]
        needle = u.ref.translate(FLIP)
        row, (past,), _ = stream(row, (site,), len(needle))
        t += len(needle)
        launch = t
        later = False
        while True:
            row, delay, _ = find(row, site, needle, past, later)
            t += delay
            if tuple(row.read(j) for j in self.sites[i:]) == target:
                break
            later, past = True, needle
        ref = u.ref
        if inc:
            copies = 2*len(ref) if ref else 1
            size = (1 << (inc-1))*copies
            _, (word,), _ = stream(row, (self.sites[i+inc-1],), size)
            ref = bytes(word)
        self.jobs.append(Reservation(release, positions, launch, t, t+max(3, len(ref))))
        return Port(row, self.sites, i+inc, ref, t)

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


def trace(port):
    return Trace(columns(port.row, 3), port.taps, 0)


def boot(row, max_rays=DEFAULT_RAYS):
    data = receive(row)
    _room(len(data.key), max_rays)
    track = Track(row, max_rays)
    u = Port(after(row, len(data.key)), (), 0, b"", len(data.key))
    for bit in data.key[:-3]:
        u = track.move(u, (bit,), 1, 0, 0)
    first = data.pc+1
    offset = len(data.table)*(2+2*len(data.table))
    track.dest = offset+3*first, offset
    u = track.move(u, data.key[-3:], 0, *track.dest)
    choice = command(trace(u), data.table, data.pc, track.dest[0])
    return track, Unit(u, data.table, data.pc, first, data.digits, choice, None)


def header(track, u):
    """Advance the alarm sensor during the first control write."""
    track.dest = track.dest[0], u.port.width+3
    return write_header(track, u)


def dispatch(track, u):
    pc, mode = u.command
    new_first = u.first+u.digits+len(u.table)+2
    i = u.offset+3*new_first
    _room(i+3*(u.digits+2), track.limit)
    port, (values, _) = header(track, u)
    prev = 0
    for k in range(u.digits):
        b, c = values
        dest = track.dest[0]+3, track.dest[1]
        port, values = track.digit(port, mode, prev, b, c, lambda tr: u.operands(tr, k+1), dest)
        prev = b

    def result(tr):
        return command(tr, u.table, pc, i), tr.raw(u.port.width+3)

    dest = i, u.port.width+3
    port, (cmd, alarm) = track.digit(port, mode, prev, *values, result, dest)
    return Unit(port, u.table, pc, new_first, u.digits+1, cmd, alarm)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    program = (("halt",),) if args.halt else (("incX", 0),)
    track, u = boot(compile_row(program, State(0, 0, 0), args.cells), args.max_rays)
    print("boot", u.port.now, "phase word", len(u.port.ref), "command", u.command)
    if args.finish:
        out = dispatch(track, u)
        port, alarm = out.port, out.alarm
        print("next command", out.command, "digits", out.digits)
    else:
        port, (_, alarm) = header(track, u)
    print("taps", len(track.sites), "probes", track.probes, "travel", track.catchup,
          "accepted", port.now, "phase word", len(port.ref), "alarm", alarm)


if __name__ == "__main__":
    main()
