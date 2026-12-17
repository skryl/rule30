"""Two independent serial Rule 30 inputs, full stationary returns and delayed tag steps."""
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import RAW, WIDTH, Loop, install, tape
from research.double_tape_pent.five_read.double_tape_pent_five_read import SITE, events
from research.double_tape_pent.radix_fifo.double_tape_pent_radix_fifo import PHASE, SITES
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes


PERIOD = 6566
PORT = -256
HEAD = 555
LAST = 559
PREFIX = (434756, 308912, 497618, 140453)
KEEP = (2, 8, 0)
SWAP = (4, 1, 1)
PARITY = (3, 3, 5)
COPY = (5, 4, 7)
HOLD = (6, 5, 8)
TAG = {"": (7, 1, 4), "0": (4, 8, 1), "1": (2, 5, 4), "01": (1, 5, 2)}
PAIRS = ("00", "01", "10", "11")


def instruction(keys):
    if len(keys) != 3 or any(type(i) is not int or i not in range(9) for i in keys):
        raise ValueError("expected three map keys from 0 through 8")
    return Loop(PREFIX + tuple(codes(keys)))


def inputs(masks):
    """Physical flips use a two-bit mask per pass. A 1 toggles that reading."""
    for i, mask in enumerate(masks):
        if mask not in PAIRS:
            raise ValueError("expected a pair of bits per edit mask")
        for j, tick in enumerate((HEAD, LAST)):
            if mask[j] == "1":
                yield PERIOD*i+tick, PORT


class Reading(NamedTuple):
    tick: int
    pending: str
    before: str
    entered: str
    packet: int
    station: int


class Trace(NamedTuple):
    records: tuple[Reading, ...]
    labels: tuple[tuple[int, int], ...]

    @property
    def zero(self):
        return tuple(t for t, q in self.labels if q == 0)


def replay(program, initial, *, masks=None, backend="auto"):
    """Sample both read instants, each return and every tick of site -500."""
    program = tuple(program)
    if initial not in range(5) or not program:
        raise ValueError("expected a nonempty program and one of five states")
    count = len(program)
    masks = ("00",)*count if masks is None else tuple(masks)
    if len(masks) != count:
        raise ValueError("expected one mask per pass")
    flips = tuple(inputs(masks))
    # The final guard supplies the full western margin for the observed cone.
    row = install(tape(map(instruction, program+(HOLD,)), backend), initial)
    windows = [(t, SITE, 1) for t in range(PERIOD*count)]
    for i in range(count):
        t = PERIOD*i
        windows.extend(((t+545, SITES[0], 4), (t+HEAD, PORT, 1), (t+LAST, PORT, 1),
                        (t+585, -272, 8), (t+PERIOD, -2, 41)))
    windows.sort()
    raw = sample(row, windows, backend, flips=flips)[1]
    labels = tuple(events(value for (_, j, _), value in zip(windows, raw) if j == SITE))
    data = (value for (_, j, _), value in zip(windows, raw) if j != SITE)
    records = []
    for i, mask in enumerate(masks):
        strip, a, b, packet, station = (next(data) for _ in range(5))
        entered = "".join(str(int(u) ^ int(v)) for u, v in zip(a+b, mask))
        q = next(k for k in range(5) if packed(station[:WIDTH[k]]) == RAW[k])
        records.append(Reading(PERIOD*i, strip[0]+strip[3], a+b, entered,
                               PACKETS.index(packed(packet)), q))
    return Trace(tuple(records), labels)


def delayed(rules, word, steps, holds=0, *, edit=None, backend="auto"):
    """Repeat only the supplied cyclic controls. The optional edit is (tag step, mask)."""
    if word not in PHASE or not rules or any(r not in TAG for r in rules):
        raise ValueError("expected a nonempty cycle over the four permitted words")
    if type(steps) is not int or steps <= 0 or type(holds) is not int or holds < 0:
        raise ValueError("expected positive step count and nonnegative hold count")
    cycle = tuple(k for rule in rules for k in (HOLD,)*holds+(TAG[rule],))
    masks = ["00"]*((1+holds)*steps)
    if edit is not None:
        step, mask = edit
        if step not in range(steps):
            raise ValueError("edit outside the observed steps")
        masks[step*(1+holds)] = mask
    controls = tuple(cycle[i % len(cycle)] for i in range(len(masks)))
    return replay(controls, PHASE[word], masks=masks, backend=backend)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", choices=tuple(PHASE), default="1")
    parser.add_argument("--rules", nargs="+", default=("01", ""))
    parser.add_argument("--steps", type=int, default=4)
    parser.add_argument("--holds", type=int, default=2)
    parser.add_argument("--edit", nargs=2, metavar=("STEP", "MASK"))
    args = parser.parse_args()
    change = None if args.edit is None else (int(args.edit[0]), args.edit[1])
    result = delayed(args.rules, args.word, args.steps, args.holds, edit=change)
    for record in result.records:
        print(record)
    print("labels", result.labels)
    print("zero events", result.zero)
