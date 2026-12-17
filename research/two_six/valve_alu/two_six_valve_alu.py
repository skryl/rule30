"""Physical Rule 30 arithmetic on the reusable two-counter header.

One-site measurements supply all three bits of each output digit.
A fresh clipped row is passed from one stage to the next. An external
scheduler still chooses the packets and times the aligned writes.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State, advance
from research.two_six.log.two_six_log import DEFAULT_RAYS, Stream, _room, parse
from research.two_six.valve.two_six_valve import Reply, Resume, install, plan, seek, snapshot


def after(r, ticks):
    if ticks < 0:
        raise ValueError("cannot sample the past")
    return Reply(advance(r.value, ticks, (1 << r.length)-1), r.length)


def splice(d, e):
    return (d & 1) | (e & 6)


def route(mode, a, b, c):
    """Little-endian lines. Each pair is a literal digit and a sampling delay."""
    if any(d not in range(6) for d in (a, b, c)):
        raise ValueError("invalid base-six digit")
    if mode == "stay":
        return (b, 316), (b, 52), (b, 9)
    if mode in ("triple", "half"):
        d = splice(b, a) if mode == "triple" else splice(c, b)
        return (d, 105), (d, 24), (d, 65)
    if mode == "twice":
        return (a, 314), (b, 24), (b, 20)
    if mode == "third":
        return (b, 314), (c, 24), (c, 20)
    raise ValueError("invalid arithmetic mode")


def delays(r, lines):
    image = sum(r.read(j) << (16-j) for j in range(17))
    return tuple(seek(image, source, 0)+delay for source, delay in lines)


class Latch(NamedTuple):
    address: int
    elapsed: int
    mi: int
    hi: int

    def digit(self, reply):
        return reply.output | (self.mi << 1) | (self.hi << 2)

    def push(self, reply, max_rays=DEFAULT_RAYS):
        """Start from the last sample. Store its digit and a new sentinel."""
        return Resume(reply, max_rays).paint(self, (self.digit(reply), 7))


def capture(r, address, mode, a, b, c):
    """Visit the two upper bits in time order, then hand over at the low bit."""
    t, m, h = delays(r, route(mode, a, b, c))
    if not max(m, h) < t <= 571 or t < 77:
        raise AssertionError(("sample order", t, m, h))
    prev = 0
    samples = {}
    for now in sorted((m, h)):
        r = after(r, now-prev)
        samples[now] = r.output
        prev = now
    return Latch(address, t, samples[m], samples[h]), after(r, t-prev)


class Stroke(NamedTuple):
    time: int
    latch: Latch
    reply: Reply
    duration: int

    @property
    def digit(self):
        return self.latch.digit(self.reply)

    @property
    def board(self):
        return after(self.reply, self.duration)


def sweep(c, r, max_rays=DEFAULT_RAYS):
    """Read the branch cell and run one entire instruction from its row.

    Stroke times count from the branch reply to the end of the write.
    The older rows retained in each yielded certificate are never read
    when producing subsequent digits.
    """
    q, mode = c.choose(r.output)
    _room(c.address+3*(q+c.width+3), max_rays)
    stream = Resume(r, max_rays)
    t = stream.paint(c, (6, 7))
    end = c.address+3
    for _ in range(q):
        t = stream.append(t, end, 6)
        end += 3
    r = after(r, t)
    i = c.address-3*c.width
    previous = 0
    for k in range(c.width+1):
        stream = Resume(r, max_rays)
        b = stream.letter(0, i) if k < c.width else 0
        higher = stream.letter(0, i+3) if k+1 < c.width else 0
        latch, reply = capture(r, end, mode, previous, b, higher)
        duration = latch.push(reply, max_rays)
        t += latch.elapsed+duration
        yield Stroke(t, latch, reply, duration)
        if k < c.width:
            r = after(reply, duration)
            previous = b
            i += 3
            end += 3


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--operation", default="incX",
                        choices=("incX", "incY", "decX", "decY", "halt"))
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    parser.add_argument("--cells", type=int, default=96)
    args = parser.parse_args()
    op = args.operation
    p = ((op, 0),) if op.startswith("inc") else (
        ((op, 0, 0),) if op.startswith("dec") else ((op,),))
    row, t = install(p, State(0, args.x, args.y), args.max_rays)
    s = Stream(row, max_rays=args.max_rays)
    c = plan(s, t)
    u = t+c.elapsed
    r = snapshot(s, u, args.cells)
    print("boot", t, "reply", u, "branch bit", r.output)
    for stroke in sweep(c, r, args.max_rays):
        v = stroke.reply.flip()
        changed = stroke.latch.push(v, args.max_rays)
        print("address", stroke.latch.address, "sample", u+stroke.time-stroke.duration,
              "digit", stroke.digit, "at", u+stroke.time,
              "flipped", stroke.latch.digit(v), "at", u+stroke.time-stroke.duration+changed)
    out = Resume(stroke.board, args.max_rays)
    table, offset = out.header(0)
    print("record", parse(out.payload(0, offset), len(table))[-1])


if __name__ == "__main__":
    main()
