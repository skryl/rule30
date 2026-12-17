"""External, clock-free acceptance of two-counter writes on live Rule 30 rays.

One phase bit and one travelling bit are needed per protected ray.
The replay batches consecutive ticks of the actual gate recurrence.
The tap positions are calibrated separately on the starting row.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_ray.overview.two_ray_stored import decode
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, bits, encode
from research.two_six.rail.two_six_rail import lane
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import capture
from research.two_six.valve_cursor.two_six_valve_cursor import alternatives
from research.two_six.valve_grid.two_six_valve_grid import block

CHUNK = 16384


def tick(phases, pulses, observations, letter):
    """The scalar Pipe.tick recurrence, with no time or period argument."""
    i = len(phases)
    if len(pulses) != i or len(observations) < i+6 or not 0 <= letter < 7:
        raise ValueError("invalid gate width or letter")
    first = int(tuple(observations[i:i+6]) == bits((letter, 7)))
    return tuple(int(p and a == b) for p, a, b in
                 zip((first,)+tuple(pulses), phases, observations))


def columns(row, n):
    """Bit d of column j records physical position j at local tick d."""
    if n < 1:
        raise ValueError("need a positive block length")
    mask = (1 << n)-1
    out = []
    a = b = 0
    for j in range(row.length):
        drive = a | b
        stride = 1
        while stride < n:
            drive ^= drive << stride
            stride *= 2
        v = (drive << 1) & mask
        if row.read(j):
            v ^= mask
        out.append(v)
        a, b = b, v
    return out


def snapshot(cols, t):
    return Reply(sum(((v >> t) & 1) << i for i, v in enumerate(cols)), len(cols))


def matches(cols, taps, phases, target, n):
    """Candidate k enters at k. Stage j tests phase j at k+j."""
    _room(len(phases)+len(target), len(taps))
    candidates = (1 << n)-1
    for j, bit in enumerate(target, len(phases)):
        v = cols[taps[j]]
        candidates &= v if bit else ~v
    for j, bit in enumerate(phases):
        v = cols[taps[j]] >> j
        candidates &= v if bit else ~v
    return candidates


class Trace(NamedTuple):
    cols: list
    taps: tuple
    local: int

    def read(self, distance, lag=0):
        return (self.cols[distance] >> (self.local+lag)) & 1

    def raw(self, i):
        return self.read(self.taps[i])

    def letter(self, i):
        return sum(self.raw(i+j) << j for j in range(3))

    def echo(self, i):
        """Read the same stationary physical cell after one or two ticks."""
        d = self.taps[i]
        right = self.read(d-1)
        left = self.read(d+1)
        mask = self.read(d+2) ^ (1-left) if right else left
        lag = 1+right
        return mask, self.read(d+lag, lag)

    def prime(self, start, end):
        return tuple(self.read(self.taps[j], j) for j in range(start, end))


def listen(row, taps, phases, target, extra=3, chunk=CHUNK):
    """Stream until the first pulse. Block size affects only replay speed."""
    _room(len(phases)+len(target), len(taps))
    if chunk <= 0:
        raise ValueError("need a positive replay block size")
    elapsed = 0
    while True:
        cols = columns(row, chunk+len(phases)+extra+1)
        valid = matches(cols, taps, phases, target, chunk)
        if valid:
            k = (valid & -valid).bit_length()-1
            return elapsed+k, Trace(cols, taps, k)
        elapsed += chunk
        row = snapshot(cols, chunk)


class Port(NamedTuple):
    row: Reply
    taps: tuple
    phase: tuple
    now: int

    @property
    def width(self):
        return len(self.phase)

    @property
    def accepted(self):
        return self.now-self.width

    def write(self, d, probe=None):
        """The first output pulse arms three new gates, one per tick."""
        if not 0 <= d < 7:
            raise ValueError("sentinel cannot be written as data")
        k, tr = listen(self.row, self.taps, self.phase, bits((d, 7)))
        value = None if probe is None else probe(tr)
        size = self.width+3
        phase = self.phase+tr.prime(self.width, size)
        row = snapshot(tr.cols, tr.local+size)
        return Port(row, self.taps, phase, self.now+k+size), value

    def digit(self, mode, a, b, c, probe):
        """The moving gate starts only after the preceding port is ready."""
        latch, reply = capture(self.row, self.width, mode, a, b, c)
        arm = self._replace(row=reply, now=self.now+latch.elapsed)
        return arm.write(latch.digit(reply), probe)


class Unit(NamedTuple):
    port: Port
    table: tuple
    pc: int
    first: int
    digits: int
    command: tuple
    alarm: int | None

    @property
    def offset(self):
        return len(self.table)*(2+2*len(self.table))

    def operands(self, tr, k):
        i = self.offset+3*(self.first+k)
        return (tr.letter(i) if k < self.digits else 0,
                tr.letter(i+3) if k+1 < self.digits else 0)


def command(tr, table, pc, i):
    mask, sample = tr.echo(i)
    choices = alternatives(table, pc, mask, tr.raw(i+1), tr.raw(i+2))
    return choices[sample]


def boot(table, state, max_rays=DEFAULT_RAYS):
    """Use a calibrated list of positions, then watch the raw input match."""
    key = encode(table, initial(table, state))
    _room(len(key), max_rays)
    seed = int(lane((0,)*5+key, max_rays).data, 2)
    calibration = Orbit(seed)
    calibration.distance(max_rays-1)
    taps = tuple(calibration.rays)
    del calibration
    size = len(key)-3
    start = Reply(seed, max(seed.bit_length(), taps[-1]+3))
    t, tr = listen(start, taps, (), key, size)
    p = decode(tuple(tr.raw(j) for j in range(len(table)*(2+2*len(table)))))
    i = len(p)*(2+2*len(p))+3*(state.pc+1)
    choice = command(tr, p, state.pc, i)
    port = Port(snapshot(tr.cols, tr.local+size), taps, tr.prime(0, size), t+size)
    return Unit(port, p, state.pc, state.pc+1, state.x+state.y+1, choice, None)


def header(u):
    """Write the control letters. Forward two operands and one alarm bit."""
    request = block(u.table, u.command[0])
    port = u.port
    _room(port.width+3*(len(request)+1), len(port.taps))
    for d in request[:-1]:
        port, _ = port.write(d)
    return port.write(request[-1], lambda tr: (u.operands(tr, 0), tr.raw(u.port.width+3)))


def dispatch(u):
    """No future digit list or acceptance time supplied by the caller."""
    pc, mode = u.command
    new_first = u.first+u.digits+len(u.table)+2
    i = u.offset+3*new_first
    _room(i+3*(u.digits+2), len(u.port.taps))
    port, (values, _) = header(u)
    prev = 0
    for k in range(u.digits):
        b, c = values
        port, values = port.digit(mode, prev, b, c, lambda tr: u.operands(tr, k+1))
        prev = b

    def result(tr):
        return command(tr, u.table, pc, i), tr.raw(u.port.width+3)

    port, (cmd, alarm) = port.digit(mode, prev, *values, result)
    return Unit(port, u.table, pc, new_first, u.digits+1, cmd, alarm)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    p = (("halt",),) if args.halt else (("incX", 0),)
    u = boot(p, State(0, 0, 0), args.max_rays)
    print("boot", u.port.accepted, "ready", u.port.now, "command", u.command)
    if args.finish:
        out = dispatch(u)
        port, alarm = out.port, out.alarm
        print("next command", out.command, "digits", out.digits)
    else:
        port, (_, alarm) = header(u)
    print("accepted", port.accepted, "ready", port.now, "alarm", alarm)


if __name__ == "__main__":
    main()
