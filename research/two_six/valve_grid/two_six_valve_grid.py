"""Branch-independent addresses and raw alarm samples on a Rule 30 orbit.

The default replay reaches the control block. Use --finish and
--max-rays 28 for the full one-instruction arithmetic checkpoint.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, Stream, _room
from research.two_six.valve.two_six_valve import Reply, Resume, install
from research.two_six.valve_alu.two_six_valve_alu import after, capture
from research.two_six.valve_cursor.two_six_valve_cursor import Ticket, alternatives, load
from research.two_six.valve_relay.two_six_valve_relay import Continuation


def count(size, first, width, n):
    """Letters before the sentinel after n steps of a size-label program."""
    if size < 1 or width < 1 or first < width+1 or n < 0:
        raise ValueError("invalid grid dimensions")
    return first+n*(size+width+3)+n*(n-1)//2


def alarm(c, n):
    """Ray carrying the alarm for transition n to n+1, numbered from zero."""
    return c.offset+3*(count(c.size, c.count, c.width, n)+1)


def frontier(c, n):
    return alarm(c, n)-3


def window(c, n, header=False):
    """Separate intervals for the control block and the full checkpoint."""
    f = frontier(c, n)+3*(c.size+2) if header else frontier(c, n+1)
    return 9 << (f-6), 9 << f


def stamp(c, t, header=False):
    """Candidate transition number from dimensions and absolute time alone.

    A window contains many non-checkpoint ticks. This recovers its unique
    transition number without claiming the supplied tick is genuine.
    """
    if t <= 0:
        return None
    lo, hi = 0, t.bit_length()
    while lo < hi:
        n = (lo+hi)//2
        f = frontier(c, n)+3*(c.size+2) if header else frontier(c, n+1)
        if f-6 < (t//9).bit_length():
            lo = n+1
        else:
            hi = n
    if lo and t < window(c, lo-1, header)[1]:
        return lo-1
    return None


def block(table, pc):
    """A guard record at label 0, then the destination label."""
    if not 0 <= pc < len(table):
        raise ValueError("invalid program address")
    flag = int(table[pc] == ("halt",))
    return (6, flag)+(0,)*(len(table)-1-pc)+(6,)*(pc+1)


class Header(NamedTuple):
    board: Reply
    time: int
    end: int
    distance: int

    @property
    def bit(self):
        return self.board.read(self.distance)


def control(c, max_rays=DEFAULT_RAYS):
    """Observe the guard after writing the whole control block."""
    letters = block(c.table, c.command[0])
    _room(c.address+3*(len(letters)+1), max_rays)
    stream = Resume(c.board, max_rays)
    t = stream.paint(c, (letters[0], 7))
    end = c.address+3
    for d in letters[1:]:
        t = stream.append(t, end, d)
        end += 3
    return Header(after(c.board, t), c.time+t, end, stream.orbit.distance(alarm(c, 0)))


def issue(c, max_rays=DEFAULT_RAYS):
    """Return the two command choices and a physical fresh-digit contact."""
    _room(c.offset+3*(count(c.size, c.count, c.width, 1)+1), max_rays)
    pc, mode = c.command
    d = control(c, max_rays)
    stream = Resume(d.board, max_rays)
    i = c.address-3*c.width
    b = stream.letter(0, i)
    higher = stream.letter(0, i+3) if c.width > 1 else 0
    latch, u = capture(d.board, d.end, mode, 0, b, higher)
    ticks = latch.push(u, max_rays)
    out = after(u, ticks)
    when = d.time+latch.elapsed+ticks
    j = Resume(out, max_rays).orbit.distance(d.end)
    x = out.read(j-1)
    y = out.read(j+1)
    mask = out.read(j+2) ^ (1-y) if x else y
    choices = alternatives(c.table, pc, mask, latch.mi, latch.hi)
    context = Continuation(d.end, latch.mi, latch.hi, mode, b, i+3, c.width-1)
    return Ticket(c.table, c.offset, count(c.size, c.count, c.width, 1), c.width+1,
                  context, when, j, 1+x, choices), out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    p = (("halt",),) if args.halt else (("incX", 0),)
    row, t = install(p, State(0, 0, 0), args.max_rays)
    c = load(Stream(row, max_rays=args.max_rays), t)
    if args.finish:
        ticket, r = issue(c, args.max_rays)
        if args.edit:
            r = r._replace(value=r.value ^ (1 << ticket.distance))
        result = ticket.resume(r, args.max_rays)
        print("contact", ticket.time, "command", result.command,
              "count", result.count, "width", result.width)
        board, when = result.board, result.time
    else:
        if args.edit:
            parser.error("--edit requires --finish")
        h = control(c, args.max_rays)
        board, when = h.board, h.time
    i = alarm(c, 0)
    distance = Resume(board, args.max_rays).orbit.distance(i)
    print("tick", when, "ray", i, "distance", distance, "bit", board.read(distance))
    if not args.edit:
        print("window", window(c, 0, not args.finish),
              "transition", stamp(c, when, not args.finish))
    if args.finish and not args.edit:
        delta = when-t
        print("lowest changed time bit", (delta & -delta).bit_length()-1)


if __name__ == "__main__":
    main()
