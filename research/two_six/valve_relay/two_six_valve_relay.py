"""Post-write feedback on a single stored Rule 30 tape.

The generic mode uses the full program header. For numerical replay
of the three-label loop, a two-bit header specifies the increment
and decrement axes. The two successors and the HALT label are fixed.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import DEFAULT_RAYS, Stream, _room, bits, encode, parse
from research.two_six.rail.two_six_rail import lane
from research.two_six.valve.two_six_valve import Plan, Reply, Resume, install, plan, seek, snapshot
from research.two_six.valve_alu.two_six_valve_alu import after, capture, sweep


class Compact(Plan):
    @property
    def address(self):
        return 2+3*self.count


def table(x, y):
    return (("incY" if x else "incX", 1), ("decY" if y else "decX", 0, 2), ("halt",))


def compact(x, y, max_rays=DEFAULT_RAYS):
    """Two physical program bits, followed by the ordinary raw log."""
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("need two axis bits")
    p = table(x, y)
    key = (x, y)+encode(p, initial(p, State(0, 0, 0)), stored=False)
    _room(len(key), max_rays)
    row = lane((0,)*5+key, max_rays)
    return row, Stream(row).orbit.phase(key)


def read(s, t, short):
    """Recover the active program, record and gate request from this row."""
    if not short:
        p, o = s.header(t)
        active = parse(s.payload(t, o), len(p))[-1]
        return p, active, plan(s, t)
    p = table(*s.orbit.word(t, 2))
    ds = s.payload(t, 2)
    active = parse(ds, len(p))[-1]
    q, digits = active
    image = sum(s.orbit.bit(t, j) << (16-j) for j in range(17))
    delta = seek(image, digits[0], p[q][0] in ("incX", "decX"))+77
    return p, active, Compact(len(p), q, p[q], len(ds), len(digits), delta)


class Continuation(NamedTuple):
    address: int
    mi: int
    hi: int
    mode: str
    previous: int
    start: int
    remain: int

    def close(self, r, max_rays):
        """Keep the actual low site and realign the two upper bits and 7."""
        _room(self.address+6, max_rays)
        f = Resume(r, max_rays)
        delay = 0
        for i, b in enumerate((self.mi, self.hi, 1, 1, 1), self.address+1):
            if f.orbit.digit(delay, i) != b:
                delay += 1 << i
        return delay

    def finish(self, r, max_rays=DEFAULT_RAYS):
        """The edit choice and the old low bit are unavailable here."""
        t = self.close(r, max_rays)
        r = after(r, t)
        previous = self.previous
        for j in range(self.remain+1):
            f = Resume(r, max_rays)
            i = self.start+3*j
            b = f.letter(0, i) if j < self.remain else 0
            c = f.letter(0, i+3) if j+1 < self.remain else 0
            end = self.address+3*(j+1)
            latch, reply = capture(r, end, self.mode, previous, b, c)
            delta = latch.push(reply, max_rays)
            t += latch.elapsed+delta
            r = after(reply, delta)
            previous = b
        return t, r


class Contact(NamedTuple):
    time: int
    board: Reply
    distance: int
    context: Continuation

    def input(self, edit):
        if edit:
            return Reply(self.board.value ^ (1 << self.distance), self.board.length)
        return self.board


def contact(s, t, short=False, cells=96):
    """Stop at the first fresh digit. All later records use the same routine."""
    _, _, c = read(s, t, short)
    reply = snapshot(s, t+c.elapsed, cells)
    stroke = next(sweep(c, reply, s.max_rays))
    b = stroke.board
    out = Resume(b, s.max_rays)
    i = c.address-3*c.width
    previous = out.letter(0, i)
    latch = stroke.latch
    context = Continuation(latch.address, latch.mi, latch.hi, c.choose(reply.output)[1],
                           previous, i+3, c.width-1)
    return Contact(t+c.elapsed+stroke.time, b, out.orbit.distance(latch.address), context)


class Result(NamedTuple):
    checkpoint: int
    table: tuple
    active: tuple
    sample: int
    zero: int
    display: tuple | None


def run(port, edit, short=False, max_rays=DEFAULT_RAYS, display=False):
    delta, r = port.context.finish(port.input(edit), max_rays)
    t = port.time+delta
    p, active, c = read(Resume(r, max_rays), 0, short)
    reply = after(r, c.elapsed)
    mark = None
    if display:
        f = Resume(reply, max_rays)
        show = f.mark(c)
        observed = f.orbit.word(show.time, show.period.bit_length()-1)[show.start:]
        if observed != bits(show.letters):
            raise AssertionError("missing physical label")
        mark = show._replace(time=t+c.elapsed+show.time)
    return Result(t, p, active, t+c.elapsed, reply.output, mark)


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
    port = contact(Stream(row, max_rays=args.max_rays), t, args.compact)
    print("boot", t, "contact", port.time, "address", port.context.address,
          "distance", port.distance, "site", port.time+14-port.distance)
    for e in (False, True):
        print("edited", e, run(port, e, args.compact, args.max_rays, args.display))


if __name__ == "__main__":
    main()
