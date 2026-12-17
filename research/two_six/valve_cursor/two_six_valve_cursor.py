"""Two increasing positions replace scans of a Rule 30 counter log.

After boot, a single stationary sample picks one of two prepared
commands. Address generation and write timing remain external.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, Stream, _room
from research.two_six.valve.two_six_valve import Plan, Reply, Resume, install, snapshot
from research.two_six.valve_alu.two_six_valve_alu import after, capture
from research.two_six.valve_echo.two_six_valve_echo import display
from research.two_six.valve_relay.two_six_valve_relay import Continuation, compact, read


class Machine(NamedTuple):
    table: tuple
    offset: int
    count: int
    width: int
    command: tuple
    board: Reply
    time: int
    elapsed: int = 0

    @property
    def address(self):
        return self.offset+3*self.count

    @property
    def size(self):
        return len(self.table)

    def mark(self, max_rays=DEFAULT_RAYS):
        d = display(Resume(self.board, max_rays), self, self.command[0])
        return d._replace(time=self.time+d.time)


def load(s, t, short=False, cells=96):
    """One program and log read. The first instruction takes its normal reply."""
    p, _, c = read(s, t, short)
    r = snapshot(s, t+c.elapsed, cells)
    return Machine(p, c.address-3*c.count, c.count, c.width, c.choose(r.output),
                   r, t+c.elapsed, c.elapsed)


def alternatives(p, pc, mask, mi, hi):
    """Prepare both choices before either physical outcome is read."""
    v = Plan(len(p), pc, p[pc], 0, 0, 0)

    def choice(raw):
        x = raw ^ mask
        y = hi | (mi ^ x)
        return v.choose(x if p[pc][0] in ("incX", "decX") else y)

    return choice(0), choice(1)


class Ticket(NamedTuple):
    table: tuple
    offset: int
    count: int
    width: int
    context: Continuation
    time: int
    distance: int
    delay: int
    choices: tuple

    def sample(self, r):
        return after(r, self.delay).read(self.distance+self.delay)

    def resume(self, r, max_rays=DEFAULT_RAYS):
        """Identical context for both futures. No earlier row or edit field."""
        command = self.choices[self.sample(r)]
        delta, out = self.context.finish(r, max_rays)
        if delta < self.delay:
            raise AssertionError("late sample")
        return Machine(self.table, self.offset, self.count, self.width, command,
                       out, self.time+delta)


def issue(c, max_rays=DEFAULT_RAYS):
    """Write one label and the first digit, with no scan for the sentinel."""
    pc, mode = c.command
    _room(c.address+3*(pc+c.width+3), max_rays)
    stream = Resume(c.board, max_rays)
    t = stream.paint(c, (6, 7))
    end = c.address+3
    for _ in range(pc):
        t = stream.append(t, end, 6)
        end += 3
    r = after(c.board, t)
    stream = Resume(r, max_rays)
    i = c.address-3*c.width
    b = stream.letter(0, i)
    higher = stream.letter(0, i+3) if c.width > 1 else 0
    latch, u = capture(r, end, mode, 0, b, higher)
    ticks = latch.push(u, max_rays)
    out = after(u, ticks)
    when = c.time+t+latch.elapsed+ticks
    j = Resume(out, max_rays).orbit.distance(end)
    x = out.read(j-1)
    y = out.read(j+1)
    mask = out.read(j+2) ^ (1-y) if x else y
    choices = alternatives(c.table, pc, mask, latch.mi, latch.hi)
    context = Continuation(end, latch.mi, latch.hi, mode, b, i+3, c.width-1)
    return Ticket(c.table, c.offset, c.count+pc+c.width+2, c.width+1,
                  context, when, j, 1+x, choices), out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--display", action="store_true")
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    if args.compact:
        row, t = compact(0, 0, args.max_rays)
    else:
        row, t = install((("incX", 0),), State(0, 0, 0), args.max_rays)
    c = load(Stream(row, max_rays=args.max_rays), t, args.compact)
    ticket, r = issue(c, args.max_rays)
    print("contact", ticket.time, "choices", ticket.choices)
    for edit in (0, 1):
        q = Reply(r.value ^ (edit << ticket.distance), r.length)
        out = ticket.resume(q, args.max_rays)
        print("sample", ticket.sample(q), "tick", ticket.time+ticket.delay,
              "command", out.command, "count", out.count, "width", out.width,
              "checkpoint", out.time)
        if args.display:
            print(out.mark(args.max_rays))


if __name__ == "__main__":
    main()
