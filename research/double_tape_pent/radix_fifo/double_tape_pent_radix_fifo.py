"""Two pending digits, one serial Rule 30 read site and an all-tick CTS detector."""
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import Loop, RAW, WIDTH, table
from research.double_tape_pent.watch.double_tape_pent_watch import BACK, PERIOD, TURN, build, hits
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS


PHASE = {"": 0, "0": 1, "1": 4, "01": 2}
ROUTE = {
    "":   (455382, 140453, 225575, 140453, 140453, 136046, 140453),
    "0":  (455382, 140453, 140453, 434273, 140453, 170973, 140453),
    "1":  (455382, 140453, 137319, 140453, 140453, 434273, 140453),
    "01": (495631, 140453, 137319, 140453, 137319, 140453, 140453),
}
COMMANDS = (434756, 402597, 140453)
WRITE = 13677
SITES = (-253, -250)
READ = -251


def instruction(rule):
    if rule not in ROUTE:
        raise ValueError("expected an empty, 0, 1 or 01 appendant")
    return table(TURN), table(BACK), Loop(COMMANDS+ROUTE[rule])


def program(rules, steps):
    """Build the controls from the cycle and the requested cone depth alone."""
    if not rules or type(steps) is not int or steps < 0:
        raise ValueError("expected a nonempty cycle and nonnegative number of steps")
    cycle = tuple(map(instruction, rules))
    return tuple(cycle[i % len(cycle)] for i in range(steps+1))


def edit_at(edit, steps):
    if edit is None:
        return None
    index, right = edit
    if index not in range(steps) or right not in (0, 1):
        raise ValueError("expected a step and one of the two pending digits")
    return PERIOD*index+WRITE, SITES[right]


class Reading(NamedTuple):
    tick: int
    written: str
    serial: str
    packet: int
    station: int


def _initial(word):
    if word not in PHASE:
        raise ValueError("expected an empty, 0, 1 or 01 queue")
    return PHASE[word]


def replay(rules, word, steps, *, edit=None, backend="auto"):
    """Read both pending sites, the serial port, packet and station on one orbit."""
    row, _ = build(program(rules, steps), _initial(word), backend)
    if not steps:
        edit_at(edit, steps)
        return ()
    windows = []
    for i in range(steps):
        t = PERIOD*i+WRITE
        windows.extend(((t, -255, 7), (t+4, READ, 1), (t+5, READ, 1),
                        (t+27, -266, 8), (PERIOD*(i+1), -2, 41)))
    raw = iter(sample(row, windows, backend, flip=edit_at(edit, steps))[1])
    records = []
    for i in range(steps):
        strip = next(raw)
        if strip[:2]+strip[3:5]+strip[6:] != "10111":
            raise AssertionError("lost a guard on the pending strip")
        a, b = next(raw), next(raw)
        state = PACKETS.index(packed(next(raw)))
        station = next(raw)
        q = next(j for j in range(5) if packed(station[:WIDTH[j]]) == RAW[j])
        records.append(Reading(PERIOD*i+WRITE, strip[2]+strip[5], a+b, state, q))
    return tuple(records)


def scan(rules, word, steps, *, edit=None, backend="auto"):
    """Check the fixed 6568-cell detector at every tick up to and including the last opening."""
    return hits(program(rules, steps), _initial(word), backend=backend, flip=edit_at(edit, steps))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", choices=tuple(PHASE))
    parser.add_argument("--rules", nargs="+", default=("01", ""))
    parser.add_argument("--steps", type=int, default=3)
    parser.add_argument("--edit", nargs=2, type=int, metavar=("STEP", "PIN"))
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    for record in replay(args.rules, args.word, args.steps, edit=args.edit):
        print(record)
    if args.scan:
        print("hits", scan(args.rules, args.word, args.steps, edit=args.edit))
