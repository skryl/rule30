"""External two-counter feedback with online Rule 30 tap discovery.

The search and the writer subscribe to the same right-moving strip.
Each runs until its next event. A writer blocked for a new tap
resumes on the strip at that discovery, without a period lookup.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.two_ray.overview.two_ray import State
from research.two_ray.overview.two_ray_stored import decode
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, encode
from research.two_six.rail.two_six_rail import lane
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after, capture
from research.two_six.valve_grid.two_six_valve_grid import block
from research.two_six.valve_pipe.two_six_valve_pipe import Port, Unit, command, listen, snapshot


@dataclass
class Scout:
    row: Reply
    limit: int = DEFAULT_RAYS
    sites: tuple = ()
    phases: tuple = ()
    now: int = 0
    probes: int = 0

    def pulse(self):
        """Next full comparator return. The empty line pulses every tick."""
        if not self.sites:
            self.row = after(self.row, 1)
            self.now += 1
            return
        delay, tr = listen(self.row, self.sites, self.phases, ())
        i = len(self.sites)
        self.row = snapshot(tr.cols, tr.local+i)
        self.now += delay+i

    def discover(self):
        """Compare one candidate bit on consecutive pulses."""
        _room(len(self.sites)+1, self.limit)
        j = self.sites[-1]+1 if self.sites else 1
        while True:
            previous = self.row.read(j)
            self.pulse()
            self.probes += 1
            if self.row.read(j) != previous:
                self.sites += (j,)
                self.phases += (self.row.read(j),)
                self.row = after(self.row, 1)
                self.now += 1
                return j
            j += 1

    def find(self, n):
        _room(n, self.limit)
        while len(self.sites) < n:
            self.discover()

    def arm(self, port):
        """Resume at the later of setup completion and six-tap discovery."""
        self.find(port.width+6)
        if port.now < self.now:
            return Port(self.row, self.sites, port.phase, self.now)
        return port._replace(taps=self.sites)

    def write(self, port, d, probe=None):
        return self.arm(port).write(d, probe)

    def digit(self, port, mode, a, b, c, probe):
        latch, reply = capture(port.row, port.width, mode, a, b, c)
        arm = port._replace(row=reply, now=port.now+latch.elapsed)
        return self.write(arm, latch.digit(reply), probe)


def boot(table, state, max_rays=DEFAULT_RAYS, cells=96, marker=False):
    key = encode(table, initial(table, state))
    _room(len(key), max_rays)
    if cells < 17:
        raise ValueError("the header requires at least 17 cells")
    seed = 1 if marker else int(lane((0,)*5+key, max_rays).data, 2)
    track = Scout(Reply(seed & ((1 << cells)-1), cells), max_rays)
    track.find(len(key))
    width = len(key)-3
    delta, tr = listen(track.row, track.sites, (), key, width)
    t = track.now+delta
    offset = len(table)*(2+2*len(table))
    p = decode(tuple(tr.raw(j) for j in range(offset)))
    choice = command(tr, p, state.pc, offset+3*(state.pc+1))
    port = Port(snapshot(tr.cols, tr.local+width), track.sites, tr.prime(0, width), t+width)
    return track, Unit(port, p, state.pc, state.pc+1, state.x+state.y+1, choice, None)


def header(track, u):
    request = block(u.table, u.command[0])
    port = u.port
    _room(port.width+3*(len(request)+1), track.limit)
    for d in request[:-1]:
        port, _ = track.write(port, d)
    return track.write(port, request[-1], lambda tr: (u.operands(tr, 0), tr.raw(u.port.width+3)))


def dispatch(track, u):
    pc, mode = u.command
    new_first = u.first+u.digits+len(u.table)+2
    i = u.offset+3*new_first
    _room(i+3*(u.digits+2), track.limit)
    port, (values, _) = header(track, u)
    prev = 0
    for k in range(u.digits):
        b, c = values
        port, values = track.digit(port, mode, prev, b, c, lambda tr: u.operands(tr, k+1))
        prev = b

    def result(tr):
        return command(tr, u.table, pc, i), tr.raw(u.port.width+3)

    port, (cmd, alarm) = track.digit(port, mode, prev, *values, result)
    return Unit(port, u.table, pc, new_first, u.digits+1, cmd, alarm)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--marker", action="store_true")
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    p = (("halt",),) if args.halt else (("incX", 0),)
    scout, u = boot(p, State(0, 0, 0), args.max_rays, args.cells, args.marker)
    print("boot", u.port.accepted, "ready", u.port.now, "command", u.command)
    if args.finish:
        out = dispatch(scout, u)
        port, alarm = out.port, out.alarm
        print("next command", out.command, "digits", out.digits)
    else:
        port, (_, alarm) = header(scout, u)
    print("tap count", len(scout.sites), "probes", scout.probes, "search tick", scout.now)
    print("accepted", port.accepted, "ready", port.now, "alarm", alarm)


if __name__ == "__main__":
    main()
