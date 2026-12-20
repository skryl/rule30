"""Three active registers as low digits of a growing binary field."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop.borrow_toggle_chain import FIRST, PERIOD, Registers, decode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_axle_dial_meter_turn import LEAD, PAD, bits


class Visit(NamedTuple):
    registers: Registers
    digits: str
    leading: int


class Edit(NamedTuple):
    visit: int
    ray: int
    tick: int
    site: int
    old: int
    natural: int
    alternative: int


def layout(d):
    """Blank west, one literal at site five, a fixed header and period-20 east."""
    if d not in (0, 1):
        raise ValueError("expected a binary literal")
    return Row(str(int(d))+"000"+bits(LEAD, 192), 5, "0", bits(PAD, 20))


def clock():
    """Pack the 129 96-tick checkpoints of the eastern return in FieldWire."""
    state = LEAD+(PAD << 192)
    checkpoints = state
    for k in range(1, 129):
        for _ in range(96):
            v = state | (((state >> 192) & 3) << 212)
            state = (v ^ ((v >> 1) | (v >> 2))) % (1 << 212)
        checkpoints |= state << (212*k)
    if state != LEAD+(PAD << 192):
        raise RuntimeError("the eastern header did not return")
    return checkpoints


def observe(d, depth, updates=None, *, backend="auto", width=96):
    """Find the changed rays of the first depth doublings and read their values.

    The rightmost change in the sampled interval is exact because FieldWire
    rules out every ray east of 8. Enlarge the interval if a tap falls outside.
    """
    if depth < 1 or width < 9:
        raise ValueError("depth must be positive and width at least nine")
    minimum = 1 << (depth-1)
    if updates is None:
        updates = minimum
    if updates < minimum:
        raise ValueError("too few visits to locate all requested taps")
    row = layout(d)
    ticks = [FIRST+PERIOD*k for k in range(updates+1)]
    while True:
        windows = [(t, i, n) for t in ticks for i, n in ((t+9-width, width), (5-t, 1))]
        engine, raw = sample(row, windows, backend)
        words, leading = raw[::2], raw[1::2]
        packed = [int(w, 2) for w in words]
        delta = [packed[0] ^ packed[1 << i] for i in range(depth)]
        if all(delta):
            break
        if width > 2*ticks[-1]+9:
            raise RuntimeError("a differing ray was required by the moving edge")
        width *= 2
    taps = tuple(8-((z & -z).bit_length()-1) for z in delta)
    visits = [Visit(decode(t, w[-9:]), "".join(w[r-9] for r in taps), int(front))
              for t, w, front in zip(ticks, words, leading, strict=True)]
    return engine, taps, visits


def cancel(d, taps, visits, digit, *, backend="auto"):
    """Cancel the first observed change of a chosen digit with one site edit."""
    if not 0 <= digit < len(taps):
        raise ValueError("digit outside observed range")
    k = next(k for k, (a, b) in enumerate(zip(visits, visits[1:]))
             if a.digits[digit] != b.digits[digit])
    ray = taps[digit]
    start = FIRST+PERIOD*k
    end = start+PERIOD
    row = layout(d)
    _, gate = sample(row, [(t, t+ray+2, 1) for t in range(start, end)], backend)
    tick = start+"".join(gate).rindex("0")
    site = tick+ray+1
    _, (result,) = sample(row, [(end, end+ray, 1)], backend, flip=(tick, site))
    return Edit(k, ray, tick, site, int(visits[k].digits[digit]),
                int(visits[k+1].digits[digit]), int(result))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("depth", type=int, nargs="?", default=5)
    parser.add_argument("--updates", type=int)
    parser.add_argument("--cancel", type=int, metavar="DIGIT")
    parser.add_argument("--clock", action="store_true")
    args = parser.parse_args()
    name, rays, steps = observe(args.bit, args.depth, args.updates)
    print(name, "moving offsets", *rays)
    print("visit tick key mode q s u raw_digits leading")
    for pos, v in enumerate(steps):
        print(pos, *v.registers, v.digits, v.leading)
    if args.cancel is not None:
        print(cancel(args.bit, rays, steps, args.cancel))
    if args.clock:
        print(hex(clock()))
