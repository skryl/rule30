"""Predict the final two-counter alignment one tick before it occurs.

Read only present and past observations for the warning. On firing,
toggle one cell on a second trajectory and advance both by one Rule 30
tick. The resulting true and counterfactual modes can be compared at
the same acceptance. Timing and comparisons remain external.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import _room, bits
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_dual.two_six_valve_dual import SYMBOL, boot, capture, command, compile_row
from research.two_six.valve_learn.two_six_valve_learn import Divider, Port, select, travel, warm
from research.two_six.valve_pipe.two_six_valve_pipe import CHUNK, columns, snapshot
from research.two_six.valve_track.two_six_valve_track import header, trace


def local(row, j):
    """Three current cells around the next absolute position."""
    return row.read(j) ^ (row.read(j-1) | row.read(j-2))


def warning(row, clock, taps, target):
    return (clock.state == clock.mask and local(row, clock.site) == clock.anchor
            and tuple(local(row, j) for j in taps) == target)


def before(row, clock, other=None):
    """Stop one tick before a divider carry. Batch predictions by current column."""
    if clock.site < 2:
        raise ValueError("the clock needs its two eastern neighbors")
    j = clock.site
    total = 0
    while True:
        cols = columns(row, CHUNK)
        forecast = cols[j] ^ (cols[j-1] | cols[j-2])
        mask = (forecast if clock.anchor else ~forecast) & ((1 << CHUNK)-1)
        needed = clock.mask+1-clock.state
        found = mask.bit_count() >= needed
        n = select(mask, needed)-1 if found else CHUNK-1
        if n:
            if clock.advance(cols, n):
                raise AssertionError("passed the first carry")
            if other is not None:
                other.advance(cols, n)
            row = snapshot(cols, n)
            total += n
        if found:
            if clock.state != clock.mask or local(row, j) != clock.anchor:
                raise AssertionError("incorrect forecast")
            return row, total


class Pulse(NamedTuple):
    launch: int
    now: int
    row: Reply
    clock: Divider
    sites: tuple
    target: tuple

    def active(self, row):
        return warning(row, self.clock, self.sites[-6:], self.target)

    def send(self, i, flip):
        j = self.sites[i]
        if self.clock.site-j <= 2:
            raise ValueError("the protected clock is too close to this pulse")
        row = self.row._replace(value=self.row.value ^ (int(flip) << j))
        if not self.active(row):
            raise AssertionError("disturbed warning")
        out = after(row, 1)
        actual = tuple(out.read(k) for k in self.sites[-6:])
        if out.read(self.clock.site) != self.clock.anchor or actual != self.target:
            raise AssertionError("missed alignment")
        return Port(out, self.sites, len(self.sites)-3, self.now+1)


def prepare(reader, u, lag, target):
    """Scan from the start of the last request, without an acceptance date."""
    i = u.width
    _room(i+6, reader.limit)
    while len(reader.sites) < i+6:
        reader.discover()
    sites = reader.sites
    if i < 4 or len(sites) != i+6 or len(target) != 6:
        raise ValueError("need a final six-tap request")
    site = sites[i-1]
    primary = Divider(site, i-1, u.row.read(site))
    row, dt, _ = warm(u.row, i, primary, sites)
    t = max(u.now+lag+3, reader.now, u.now+dt)+sites[-1]+2
    row, _ = travel(row, primary, t-u.now-dt)
    j = sites[i-2]
    row, dt = before(row, Divider(j, i-2, row.read(j)), primary)
    t += dt
    launch = t+1
    while not warning(row, primary, sites[-6:], target):
        cols = columns(row, 2)
        primary.advance(cols, 1)
        row, dt = before(snapshot(cols, 1), primary)
        t += dt+1
    return Pulse(launch, t, row, primary, sites, target)


def observe(reader, u):
    """Replay a full sweep up to the trigger. Then fork the final physical tick."""
    pc, mode = u.command
    i = u.offset+3*(u.first+u.digits+len(u.table)+2)
    _room(i+3*(u.digits+2), reader.limit)
    op = u.table[pc][0]
    if op not in ("decX", "decY"):
        raise ValueError("the receiving operation must be conditional")
    b, (values, _) = header(reader, u)
    prev = SYMBOL[0]
    for k in range(u.digits):
        x, y = values
        dest = reader.dest[0]+3, reader.dest[1]
        b, values = reader.digit(b, mode, prev, x, y, lambda tr: u.operands(tr, k+1), dest)
        prev = x
    lag, d = capture(b.row, mode, prev, *values)
    pulse = prepare(reader, b, lag, bits((d, 7)))
    j = i if op == "decX" else i+2
    branches = []
    for edit in (False, True):
        out = trace(pulse.send(j, edit))
        branches.append((command(out, u.table, pc, i), out.raw(u.port.width+3)))
    return pulse, j, tuple(branches)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=28)
    args = parser.parse_args()
    p = (("decX", 0, 0),)
    reader, u = boot(compile_row(p, State(0, 0, 0), args.cells), args.max_rays)
    print("boot", u.port.now, "command", u.command)
    pulse, i, (original, edited) = observe(reader, u)
    print("launch", pulse.launch, "warning", pulse.now, "hit", pulse.now+1)
    print("depth", pulse.sites[i], "clock", pulse.clock.site, "targets", pulse.sites[-6:])
    print("natural", original, "edited", edited)


if __name__ == "__main__":
    main()
