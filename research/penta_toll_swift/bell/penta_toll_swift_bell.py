"""A stationary alarm driven by a gate and a growing Rule 30 clock."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import Row


# In coordinates j = site + tick - D the background has period five.
# Bit i gives residue i modulo eight. Only negative j are supplied by it.
BACKGROUND = (7, 19, 123, 18, 126)


class Clock(NamedTuple):
    ray: int
    start: int
    period: int
    data: str


class Contact(NamedTuple):
    period: int
    tick: int
    site: int
    next_report: int
    arrival: int
    original: tuple
    changed: tuple


class Run(NamedTuple):
    gate: int
    reports: tuple
    clocks: tuple
    contacts: tuple


def distance(n):
    if n < 0:
        raise ValueError("negative delay parameter")
    return 8*(n+3)


def seed(n, a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("two literal bits required")
    return Row(f"111{a}0{b}00", distance(n), "00000111", "11100000")


def advance(state, tick, mask):
    extended = (state << 2) | (BACKGROUND[tick % 5] >> 6)
    return (extended ^ ((extended >> 1) | (extended >> 2))) & mask


def read(state, tick, ray):
    if ray < 0:
        return (BACKGROUND[tick % 5] >> (ray % 8)) & 1
    return (state >> ray) & 1


def channels(state, tick, origin, gap=8):
    j = tick-origin
    return tuple(read(state, tick, j-i) ^ read(state, tick, j-i-gap) for i in (0, 1))


def orbit(n, a, b, through, flip=False):
    """The packed states are exact through ray 'through'. No right boundary is used."""
    if through < 20:
        raise ValueError("choose at least twenty ticks")
    literal = seed(n, a, b)
    mask = (1 << (through+1))-1
    state = int.from_bytes(bytes([7])*(through//8+1), "little")
    state = ((state & ~255) | int(literal.data[::-1], 2)) & mask
    rows = []
    for tick in range(through+1):
        if tick == 10:
            gate = read(state, tick, 8)
            if flip:
                state ^= 1 << 8
        rows.append(state)
        state = advance(state, tick, mask)
    return gate, rows


def word(rows, j, tick, width):
    return "".join(str(read(rows[t], t, j)) for t in range(tick, tick+width))


def rounds(rows, first):
    """Read settled columns, using the previous width as the settling bound."""
    j, tick, width = first, (10 if first == 8 else 20), 5
    while tick+width <= len(rows):
        data = word(rows, j, tick, width)
        if data in (data*2)[1:-1]:
            raise RuntimeError("the observed width is not the least period")
        yield Clock(j, tick, width, data)
        while True:
            j += 1
            tick += width
            if tick+width > len(rows):
                return
            if "1" not in word(rows, j, tick, width):
                prior = word(rows, j-1, tick, width)
                if prior.count("1") % 2:
                    width *= 2
                j += 1
                break


def scatter(data):
    """Finite circular-word calculation, separate from the physical replay.

    For a nonzero middle column b, solve c[t+1] = a[t] XOR (b[t] OR c[t])
    by doubling the length of the composed Boolean maps. A one in b
    resets the map so at most a full period is needed to determine c.
    """
    width = len(data)
    if not width or set(data)-set("01"):
        raise ValueError("a nonempty binary word is required")
    mask = (1 << width)-1
    a, b = 0, int(data[::-1], 2)
    steps = 0
    while b:
        value = a ^ b
        link = mask ^ b
        value = ((value << 1) | (value >> (width-1))) & mask
        link = ((link << 1) | (link >> (width-1))) & mask
        d = 1
        while link:
            value ^= link & ((value << d) | (value >> (width-d)))
            link &= (link << d) | (link >> (width-d))
            d *= 2
        a, b = b, value
        steps += 1
    return steps, format(a, f"0{width}b")[::-1]


def contact(rows, origin, reports, old, new):
    """Check the first guaranteed disagreement and its stationary consequence."""
    j = new.ray
    tick = max(new.start, origin+j+9)
    if tick+old.period >= len(rows):
        return None
    if read(rows[tick], tick, j) == read(rows[tick], tick, j-8):
        tick += old.period
    if read(rows[tick], tick, j) == read(rows[tick], tick, j-8):
        raise RuntimeError("new period did not force a disagreement")
    site = origin+j-tick
    deadline = tick-site
    if deadline >= len(rows):
        return None
    report = next((t for t in reports if tick <= t <= deadline), None)
    if report is None:
        raise RuntimeError("no stationary report by the distance deadline")
    arrival = deadline-9
    changed = rows[tick] ^ (1 << j)
    mask = (1 << len(rows))-1
    for t in range(tick, arrival):
        changed = advance(changed, t, mask)
    left = channels(rows[arrival], arrival, origin)
    right = channels(changed, arrival, origin)
    if (left[0], left[1] ^ 1) != right:
        raise RuntimeError("wrong response to an isolated high-period change")
    return Contact(new.period, tick, site, report, arrival, left, right)


def replay(n, a, b, through=1600, flip=False):
    origin = distance(n)
    if through < origin+16:
        raise ValueError("horizon does not include both possible first dates")
    generated, rows = orbit(n, a, b, through, flip)
    if generated != int(a or not b):
        raise RuntimeError("wrong generated gate")
    active = a or b or flip
    route = (16 if generated ^ flip else 8) if active else 0
    reports = tuple(t for t, state in enumerate(rows) if any(channels(state, t, origin)))
    if (reports[0] if reports else None) != (origin+route if route else None):
        raise RuntimeError("wrong first alarm")
    clocks = tuple(rounds(rows, route)) if route else ()
    contacts = []
    for old, new in zip(clocks, clocks[1:]):
        if new.period == old.period*2:
            result = contact(rows, origin, reports, old, new)
            if result is not None:
                contacts.append(result)
    return Run(generated, reports, clocks, tuple(contacts))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--through", type=int, default=1600)
    parser.add_argument("--details", action="store_true")
    parser.add_argument("--next", action="store_true", help="compute the next return of a 20-bit word")
    args = parser.parse_args()
    try:
        print("Inputs   Generated   Flipped   First   Reports   Widths")
        for a in (0, 1):
            for b in (0, 1):
                for flip in (False, True):
                    result = replay(args.delay, a, b, args.through, flip)
                    first = str(result.reports[0]) if result.reports else "never"
                    print(f"{a}{b}       {result.gate:9}   {int(flip):7}   {first:>5}   "
                          f"{len(result.reports):7}   ", *(w.period for w in result.clocks))
                    if args.next and (a, b, flip) == (0, 1, False):
                        twenty = next((w for w in result.clocks if w.period == 20), None)
                        if twenty is None:
                            raise ValueError("--next needs enough ticks to settle a twenty-bit word")
                        d, out = scatter(twenty.data)
                        print("  Circular return distance", d, "output", out)
                        print("  Predicted next ray", twenty.ray+d+1, "tick", twenty.start+d*20,
                              "width", 20*(1+out.count("1") % 2))
                    if args.details:
                        for w in result.clocks:
                            print("  Ray", w.ray, "tick", w.start, "period", w.period, "word", w.data)
                        for v in result.contacts:
                            print("  Tick", v.tick, "site", v.site, "next report", v.next_report,
                                  "channels at", v.arrival, v.original, "versus", v.changed)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
