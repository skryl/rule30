"""Forward two physical status flags to the next two-counter instruction.

The raw sample is at the same stationary site and time on both
counterfactuals. Only the earlier neighboring cells set its polarity
and delay. The new branch uses no fresh phase search.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, Stream, bits, parse
from research.two_six.rail.two_six_rail import Display
from research.two_six.valve.two_six_valve import Plan, Resume, install
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_relay.two_six_valve_relay import Compact, compact, contact, table


class Flags(NamedTuple):
    x: int
    y: int


class Sample(NamedTuple):
    delay: int
    mask: int
    raw: int
    flags: Flags


def sense(r, j, mi, hi):
    """Read three neighbors, then the same stationary contact after 1 or 2 ticks."""
    right = r.read(j-1)
    left = r.read(j+1)
    mask = r.read(j+2) ^ (1-left) if right else left
    delay = 1+right
    # The frame moves east at one site per tick.
    raw = after(r, delay).read(j+delay)
    b = mask ^ raw
    return Sample(delay, mask, raw, Flags(b, hi | (mi ^ b)))


def decide(s, flags, short):
    """Use the raw log for positions and label only."""
    if short:
        p, o = table(*s.orbit.word(0, 2)), 2
    else:
        p, o = s.header(0)
    ds = s.payload(0, o)
    pc, digits = parse(ds, len(p))[-1]
    c = (Compact if short else Plan)(len(p), pc, p[pc], len(ds), len(digits), 0)
    bit = flags.x if c.op[0] in ("incX", "decX") else flags.y
    return c, c.choose(bit)


def display(s, c, q):
    ds = (6,)*(q+1)+((7,) if q < c.size-1 else ())
    t = s.paint(c, ds)
    period = 1 << (c.address+3*len(ds))
    if s.orbit.word(t, c.address+3*len(ds))[c.address:] != bits(ds):
        raise AssertionError("missing branch label")
    return Display(t, q, c.address, ds, period)


class Result(NamedTuple):
    sample: Sample
    checkpoint: int
    choice: tuple
    display: Display | None


def forward(r, j, context, short=False, max_rays=DEFAULT_RAYS, show=False):
    """The call receives a fresh strip, contact distance and retained context."""
    sample = sense(r, j, context.mi, context.hi)
    t, checkpoint = context.finish(r, max_rays)
    if t < sample.delay:
        raise AssertionError("late sample")
    s = Resume(checkpoint, max_rays)
    c, choice = decide(s, sample.flags, short)
    mark = None
    if show:
        d = display(s, c, choice[0])
        mark = d._replace(time=t+d.time)
    return Result(sample, t, choice, mark)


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
    p = contact(Stream(row, max_rays=args.max_rays), t, args.compact)
    print("contact", p.time, "site", p.time+14-p.distance)
    for e in (False, True):
        a = forward(p.input(e), p.distance, p.context, args.compact, args.max_rays, args.display)
        print("edited", e, "sample tick", p.time+a.sample.delay, a.sample)
        print("checkpoint", p.time+a.checkpoint, "choice", a.choice)
        if a.display is not None:
            print(a.display._replace(time=p.time+a.display.time))


if __name__ == "__main__":
    main()
