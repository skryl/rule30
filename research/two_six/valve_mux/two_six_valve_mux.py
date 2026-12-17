"""Four-port comparison lines for the stationary-loader two-counter observer.

Panel.tick is the direct gate recurrence. The longer replay batches time
with bitsets and checks that the two shared read ports never collide.
Port addresses and the growing delay registers remain external.
"""

from argparse import ArgumentParser
from collections import deque
from functools import lru_cache

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, bits
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_loader.two_six_valve_loader import compile_row, receive
from research.two_six.valve_pipe.two_six_valve_pipe import CHUNK, Port, Trace, Unit, columns, command, snapshot
from research.two_six.valve_scout.two_six_valve_scout import Scout, dispatch, header


@lru_cache(maxsize=128)
def skew(width):
    """Virtual slots 0 through width inclusive, chosen at line construction."""
    if width < 0:
        raise ValueError("negative comparison width")
    out = []
    for t in range(2*width+1):
        if all((t-d) % (1 << j) for j, d in enumerate(out) if j >= 2):
            out.append(t)
            if len(out) == width+1:
                return tuple(out)
    raise AssertionError("insufficient comparison slots")


class Panel:
    """One scalar line, driven by a Boolean start bit and live tap callback."""

    def __init__(self, phase):
        self.phase = tuple(phase)
        self.slots = skew(len(phase))
        dates = [t//2 for t in self.slots]
        dates.append(len(phase))
        self.delays = [deque([0]*(b-a)) for a, b in zip(dates, dates[1:])]
        self.ports = ()

    def tick(self, start, read):
        """read(j) observes only the presently requested tap in this tick."""
        ports = [None]*4
        bit = int(bool(start))
        for j, pipe in enumerate(self.delays):
            if bit and j < len(self.phase):
                p = j if j < 2 else 2+(self.slots[j] & 1)
                if ports[p] is not None:
                    raise ValueError("conflicting input phases")
                ports[p] = j
                bit = int(read(j) == self.phase[j])
            pipe.append(bit)
            bit = pipe.popleft()
        self.ports = tuple(ports)
        return bit


def matches(cols, taps, phase, target, n, carry=(0, 0)):
    """Batch n starts, returning surviving starts and outstanding read masks."""
    i = len(phase)
    _room(i+len(target), len(taps))
    if n <= 0:
        raise ValueError("need a positive number of starts")
    candidates = (1 << n)-1
    for j, bit in enumerate(target, i):
        v = cols[taps[j]]
        candidates &= v if bit else ~v
    busy = list(carry)
    slots = skew(i)
    for j, bit in enumerate(phase):
        date, side = divmod(slots[j], 2)
        requests = candidates << date
        if j >= 2:
            if busy[side] & requests:
                raise ValueError("two requests on the same shared port")
            busy[side] |= requests
        samples = cols[taps[j]] & requests
        candidates &= (samples if bit else ~samples) >> date
    return candidates, (busy[0] >> n, busy[1] >> n)


def listen(row, taps, phase, target, chunk=CHUNK):
    """Earliest input generating a pulse after the protected width delay."""
    _room(len(phase)+len(target), len(taps))
    elapsed = 0
    carry = (0, 0)
    while True:
        cols = columns(row, chunk+len(phase)+4)
        valid, carry = matches(cols, taps, phase, target, chunk, carry)
        if valid:
            k = (valid & -valid).bit_length()-1
            return elapsed+k, Trace(cols, taps, k)
        elapsed += chunk
        row = snapshot(cols, chunk)


def latch(tr, j):
    """A delayed sample of a candidate or target channel."""
    return tr.read(tr.taps[j], skew(j)[j]//2)


class Tracker(Scout):
    prepared = None

    def pulse(self):
        if not self.sites:
            self.row = after(self.row, 1)
            self.now += 1
            return None
        k, tr = listen(self.row, self.sites, self.phases, ())
        i = len(self.sites)
        self.row = snapshot(tr.cols, tr.local+i)
        self.now += k+i
        return tr

    def discover(self):
        i = len(self.sites)
        _room(i+1, self.limit)
        j = self.sites[-1]+1 if i else 1
        while True:
            old = self.row.read(j)
            tr = self.pulse()
            self.probes += 1
            if self.row.read(j) != old:
                phase = self.row.read(j) if not i else tr.read(j, skew(i)[i]//2)
                self.sites += (j,)
                self.phases += (phase,)
                self.row = after(self.row, 1)
                self.now += 1
                return j
            j += 1

    def prepare(self, key):
        """One new key bit per extension while the scout seeks the sentinel."""
        width = len(key)-3
        self.find(width)
        now = max(self.now, len(key))
        row = after(self.row, now-self.now)
        phase = ()
        for i, bit in enumerate(key[:width]):
            k, tr = listen(row, self.sites, phase, (bit,))
            now += k+i+1
            phase += (latch(tr, i),)
            row = snapshot(tr.cols, tr.local+i+1)
        self.prepared = now
        self.find(len(key))
        if now > self.now:
            raise AssertionError("serial phase preparation missed the deadline")
        return phase

    def write(self, port, d, probe=None):
        if not 0 <= d < 7:
            raise ValueError("sentinel cannot be written as data")
        arm = self.arm(port)
        k, tr = listen(arm.row, arm.taps, arm.phase, bits((d, 7)))
        value = None if probe is None else probe(tr)
        size = arm.width+3
        phase = arm.phase+tuple(latch(tr, j) for j in range(arm.width, size))
        row = snapshot(tr.cols, tr.local+size)
        return Port(row, arm.taps, phase, arm.now+k+size), value


def boot(row, max_rays=DEFAULT_RAYS):
    data = receive(row)
    _room(len(data.key), max_rays)
    track = Tracker(row, max_rays)
    phase = track.prepare(data.key)
    k, tr = listen(track.row, track.sites, phase, data.key[-3:])
    width = len(phase)
    first = data.pc+1
    offset = len(data.table)*(2+2*len(data.table))
    choice = command(tr, data.table, data.pc, offset+3*first)
    port = Port(snapshot(tr.cols, tr.local+width), track.sites, phase, track.now+k+width)
    return track, Unit(port, data.table, data.pc, first, data.digits, choice, None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    table = (("halt",),) if args.halt else (("incX", 0),)
    track, u = boot(compile_row(table, State(0, 0, 0), args.cells), args.max_rays)
    print("prepared", track.prepared, "all taps", track.now, "boot", u.port.accepted,
          "ready", u.port.now, "command", u.command)
    if args.finish:
        out = dispatch(track, u)
        port, alarm = out.port, out.alarm
        print("next command", out.command, "digits", out.digits)
    else:
        port, (_, alarm) = header(track, u)
    print("taps", len(track.sites), "probes", track.probes,
          "accepted", port.accepted, "ready", port.now, "alarm", alarm)


if __name__ == "__main__":
    main()
