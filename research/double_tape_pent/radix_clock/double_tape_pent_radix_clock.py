"""One-pass cyclic tag replay. Compare a single Rule 30 column on every tick."""
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import Loop, install, tape
from research.double_tape_pent.radix_fifo.double_tape_pent_radix_fifo import COMMANDS, PHASE, READ, SITES
from research.general.orbits.orbits import sample
from research.two.five_maps.two_five_maps import CODES


PERIOD = 6566
COLUMN = -535
WRITE = 545
# -1 costs one command. Each numbered map costs two.
ROUTE = {
    False: {
        "":   (-1, 6, 5, 4),
        "0":  (-1, 4, 2, -1, -1),
        "1":  (7, 0, -1, 4),
        "01": (3, 8, 8, -1),
    },
    True: {
        "":   (8, 5, 0, -1),
        "0":  (2, 7, -1, 0),
        "1":  (-1, 0, 8, 0),
        "01": (-1, -1, 2, 0, -1),
    },
}


def instruction(mark, rule):
    if rule not in PHASE:
        raise ValueError("expected an empty, 0, 1 or 01 appendant")
    commands = list(COMMANDS)
    for k in ROUTE[mark][rule]:
        if k != -1:
            commands.append(CODES[k])
        commands.append(CODES[1])
    return Loop(commands)


def program(rules, steps):
    """One extra pass supplies the left margin of the observed cone."""
    if not rules or type(steps) is not int or steps < 0:
        raise ValueError("expected a nonempty cycle and nonnegative number of steps")
    cycle = tuple(instruction(i+1 == len(rules), r) for i, r in enumerate(rules))
    return tuple(cycle[i % len(cycle)] for i in range(steps+1))


def alarms(column, lag):
    """Return completion dates, including comparisons that straddle an edit."""
    gaps = tuple(t for t in range(lag, len(column)) if column[t] != column[t-lag])
    pulses = tuple(t for t in range(4781, len(column)) if column[t] == "1"
                   and column[t-101] == "0" and column[t-4680] == "0"
                   and column[t-4781] == "1")
    return gaps, pulses


class Trace(NamedTuple):
    column: str
    written: tuple[str, ...]
    serial: tuple[str, ...]
    gaps: tuple[int, ...]
    pulses: tuple[int, ...]


def replay(rules, word, steps, *, edit=None, backend="auto"):
    """Sample [0, 6566*steps) and the pending slots on the same raw orbit."""
    loops = program(rules, steps)
    if word not in PHASE:
        raise ValueError("expected an empty, 0, 1 or 01 queue")
    flip = None
    if edit is not None:
        i, right = edit
        if i not in range(steps) or right not in (0, 1):
            raise ValueError("expected a step and one of the two pending digits")
        flip = (i*PERIOD+WRITE, SITES[right])
    if not steps:
        return Trace("", (), (), (), ())
    row = install(tape(loops, backend), PHASE[word])
    windows = [(t, COLUMN, 1) for t in range(PERIOD*steps)]
    for i in range(steps):
        t = PERIOD*i+WRITE
        windows.extend(((t, SITES[0], 4), (t+4, READ, 1), (t+5, READ, 1)))
    windows.sort()
    # The optional edit follows the pending sample and precedes both reads.
    raw = iter(sample(row, windows, backend, flip=flip)[1])
    bits, written, serial = [], [], []
    for _, site, _ in windows:
        value = next(raw)
        if site == COLUMN:
            bits.append(value)
        elif site == READ:
            serial.append(value)
        else:
            written.append(value[0]+value[3])
    column = "".join(bits)
    pairs = tuple(a+b for a, b in zip(serial[::2], serial[1::2]))
    return Trace(column, tuple(written), pairs, *alarms(column, PERIOD*len(rules)))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=tuple(PHASE))
    parser.add_argument("--rules", nargs="+", default=("01", ""))
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--edit", nargs=2, type=int, metavar=("STEP", "PIN"))
    args = parser.parse_args()
    trace = replay(args.rules, args.word, args.steps, edit=args.edit)
    print("written", trace.written)
    print("serial", trace.serial)
    print("ticks", len(trace.column))
    print("gaps", trace.gaps)
    print("pulses", trace.pulses)
