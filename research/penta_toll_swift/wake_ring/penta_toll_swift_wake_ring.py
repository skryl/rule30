"""Two stationary reports from successive uses of one stored Rule 30 bit."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.penta_toll_swift.bell.penta_toll_swift_bell import (
    advance, channels, orbit, read, rounds,
)


# Ray j at tick t is physical site 24+j-t.
ORIGIN, LOW, HIGH = 24, 91, 114
SOURCE, TURNS = 722, (1010, 1020)


class Use(NamedTuple):
    tick: int
    left: int
    lower: int
    control: int
    middle: int
    stored: int
    output: int
    arrival: int
    channels: tuple
    control_change: tuple
    output_change: tuple


class Replay(NamedTuple):
    source: int
    uses: tuple
    states: tuple
    delay: int
    control_ticks: tuple
    changes: tuple


def site(tick, ray):
    return ORIGIN+ray-tick


def change(rows, tick, ray):
    """A separate one-cell comparison, with no later writes."""
    if not 0 <= tick < len(rows) or not 0 <= ray < len(rows):
        raise ValueError("the changed cell is outside the replay")
    out = rows[:tick]
    state = rows[tick] ^ (1 << ray)
    mask = (1 << len(rows))-1
    for t in range(tick, len(rows)):
        out.append(state)
        state = advance(state, t, mask)
    return out


def cell(rows, t, ray):
    return read(rows[t], t, ray)


def station(rows, t):
    return channels(rows[t], t, ORIGIN)


def operation(rows, t):
    left = site(t, HIGH-2)
    arrival = t-9-left
    if arrival >= len(rows):
        raise ValueError("the horizon misses the arrival")
    lower, control, middle, stored = (cell(rows, t, j) for j in (LOW, HIGH-2, HIGH-1, HIGH))
    output = cell(rows, t+1, HIGH)
    if middle != 0 or output != control ^ stored:
        raise RuntimeError("the observed cell is not the XOR output")
    altered_c = change(rows, t, HIGH-2)
    altered_q = change(rows, t+1, HIGH)
    if cell(altered_c, t+1, HIGH) == output:
        raise RuntimeError("control did not change the physical output")
    return Use(t, left, lower, control, middle, stored, output, arrival, station(rows, arrival),
               station(altered_c, arrival), station(altered_q, arrival))


def block(rows, start):
    """Both bits are actual cells on the same row at each date."""
    bits = tuple((cell(rows, t, LOW), cell(rows, t, HIGH)) for t in range(start, start+20, 5))
    if len(set(bits)) != 4:
        raise RuntimeError("missing joint assignment")
    return bits


def transfer(rows, other):
    """Compare the same control throughout the suffix after the reset bound."""
    clocks = list(rounds(rows, 16))
    if [(v.ray, v.start, v.period) for v in clocks[:3]] != [(16, 20, 5), (91, 390, 10), (114, 610, 20)]:
        raise RuntimeError("unexpected clock positions")
    old, new = clocks[1:3]
    length = new.ray-old.ray-1
    delay = length*old.period
    last = SOURCE+delay-1
    controls = []
    for t in range(SOURCE+delay, len(rows)-1):
        if any(cell(r, t, HIGH-1) for r in (rows, other)):
            raise RuntimeError("the zero separator did not return")
        if cell(rows, t, HIGH-2) != cell(other, t, HIGH-2):
            before = cell(rows, t, HIGH) != cell(other, t, HIGH)
            after = cell(rows, t+1, HIGH) != cell(other, t+1, HIGH)
            if before == after:
                raise RuntimeError("control failed to switch the stored difference")
            controls.append(t)
            last = t
        if t-last > length:
            raise RuntimeError("no changed control by the deadline")
    return delay, tuple(controls)


def replay(b, flip=False, through=2000):
    if b not in (0, 1) or through < 1895:
        raise ValueError("B must be one bit and the horizon at least 1895")
    _, rows = orbit(0, 1, b, through)
    other = change(rows, SOURCE, LOW)
    delay, controls = transfer(rows, other)
    chosen = other if flip else rows
    source = cell(chosen, SOURCE, LOW)
    v = b ^ int(flip)
    if source != 1-v:
        raise RuntimeError("unexpected source bit")
    uses = tuple(operation(chosen, t) for t in TURNS)
    for h, op in enumerate(uses):
        if (op.lower, op.control, op.stored, op.output) != (v, v, h, h ^ v):
            raise RuntimeError("wrong transfer")
        if op.channels != (0, op.output) or op.control_change != (0, 1-op.output) or op.output_change != op.control_change:
            raise RuntimeError("wrong stationary response")
    changes = tuple(t for t in range(SOURCE, through+1) if any(station(rows, t)) != any(station(other, t)))
    return Replay(source, uses, block(chosen, TURNS[0]), delay, controls, changes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=2000)
    parser.add_argument("--details", action="store_true")
    args = parser.parse_args()
    try:
        print("B   Reversed   Stored at 722   Controls   Outputs   Alarm at 1875 and 1895")
        for b in (0, 1):
            for flip in (False, True):
                r = replay(b, flip, args.through)
                controls = ''.join(str(v.control) for v in r.uses)
                outputs = ''.join(str(v.output) for v in r.uses)
                alarm = ''.join(str(int(any(v.channels))) for v in r.uses)
                print(f"{b}   {int(flip):8}   {r.source:13}   {controls:>8}   {outputs:>7}   {alarm}")
                if args.details:
                    print("  Joint states at five-tick spacing", r.states)
                    print("  After", r.delay, "ticks", len(r.control_ticks), "controls change through", args.through-1)
                    print("  The two rows differ at", len(r.changes), "alarm dates through", args.through)
                    for v in r.uses:
                        print("  Tick", v.tick, "sites", v.left, "to", v.left+2,
                              (v.control, v.middle, v.stored), "output", v.output)
                        print("  At", v.arrival, v.channels, "with control or output reversed",
                              v.control_change, v.output_change)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
