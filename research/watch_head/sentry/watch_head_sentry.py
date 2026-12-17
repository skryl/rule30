"""A recurring Rule 30 receiver downstream of a generated Queue bit.

Read the fixed 01 detector at every tick. Compare both one-symbol tapes
and, optionally, run separate one-cell perturbations. The copy program
has one rule and one marked phase.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Board, Program, evolve, header, launch
from research.general.orbits.orbits import sample
from research.watch_head.siren.watch_head_siren import setup, spacer
from research.watch.program.watch_program import STABLE


CORE = 0xABF1DE4
SPACER = 0x7E4A
LINE = 0xF197F
PANEL = Board(0, header(Program(("1",))))
VALID = frozenset((1, 2, 6, 9, 10, 14))

# Probe coordinates, used only after installation.
WRITE = (3136, 3180)
PIN = (17233, 29)


def tick(y, c):
    return ((y << 1) | c) ^ (y | (y >> 1))


def cycle(y):
    for i in range(20):
        y = tick(y, (LINE >> i) & 1)
    return y


def active(y):
    return y % 128 == 89 or y % 256 == 57


def frontier(marked):
    """All 36-bit prefixes allowing an arbitrary incoming bit on every tick."""
    s = {CORE + (a << 28) for a in range(256)
         if a % 16 in VALID and active(a) == marked}
    for t in range(21):
        yield s
        s = {tick(x | (b << 36), 958 >> (t % 10) & 1) % (1 << 36)
             for x in s for b in (0, 1)}


def board(bit):
    """The two placements differ only on the retained Queue rays."""
    if bit not in (0, 1):
        raise ValueError("one binary symbol required")
    prefix = spacer(CORE + (SPACER << 28), 43)
    return setup(str(int(bit)), 4, prefix, PANEL)


@dataclass(frozen=True)
class Record:
    tape: int
    change: str | None
    sender: int
    pin: int
    early: int
    flag: int
    first: int | None
    stable: int | None


def replay(bit, change=None, backend="auto"):
    """Verify the ordinary trajectory, or a single diagnostic perturbation.

    Sender and pin readings are sampled immediately before any test flip.
    No probe appears in the initial row.
    """
    if change not in (None, "sender", "pin"):
        raise ValueError("unknown diagnostic")
    place = board(bit)
    flip = {"sender": WRITE, "pin": PIN}.get(change)
    stop = 26000 if not (change == "sender" and not bit) else 38000
    width = PANEL.distance(4)+len(PANEL.header)
    windows = [(t, 0, 37) for t in range(stop+1)]
    for t in (0, 64, 192, WRITE[0]):
        windows.append((t, t+44, width))
    windows.sort()
    mode, samples = sample(place.row, windows, backend, flip=flip)
    rows = []
    upper = {}
    for (t, i, _), bits in zip(windows, samples, strict=True):
        if i == 0:
            rows.append(bits)
        else:
            upper[t] = int(bits[::-1], 2)

    raw = 15 << PANEL.distance(4)
    for t, word in upper.items():
        if word != evolve(raw, 1+PANEL.P*place.age+t):
            raise AssertionError(("retained half-line", t))
    end = WRITE[0] if bit else 192
    if upper[end] != evolve(raw, 1+PANEL.P*launch(3, "1" if bit else "")):
        raise AssertionError("wrong generated tape")
    if bit:
        other = evolve(raw, 1+PANEL.P*launch(3, "0"))
        if upper[end] ^ other != 1:
            raise AssertionError("the selected ray must distinguish one from zero")

    # Independently follow the growing word until the first activation,
    # or until an intervention at the receiving pin interrupts that round.
    y = SPACER + (upper[0] << 15)
    for t in range(0, stop, 20):
        if (y % 16 not in VALID or int(rows[t][1:29][::-1], 2) != CORE
                or int(rows[t][29:37][::-1], 2) != y % 256):
            raise AssertionError(("receiver invariant", t))
        if int(rows[t+13][29]) != active(y):
            raise AssertionError(("pin value", t))
        if change == "pin" and t+13 == PIN[0]:
            break
        if active(y):
            break
        if change == "sender" and t <= WRITE[0] < t+20:
            for i in range(20):
                if t+i == WRITE[0]:
                    y ^= 1 << (WRITE[1]-29)
                y = tick(y, (LINE >> i) & 1)
        else:
            y = cycle(y)

    early = next(t for t, x in enumerate(rows) if x[25:29] == "1111")
    flag = next(t for t, x in enumerate(rows) if x[25:29] == "0110")
    first = next((t for t, x in enumerate(rows) if x[:2] == "01"), None)
    stable = next((t for t in range(0, len(rows) if first is None else first, 10)
                   if int(rows[t][1:14][::-1], 2) in STABLE), None)
    if (first is None) == (stable is None):
        raise AssertionError("expected one first report or an earlier silence certificate")
    return mode, Record(bit, change, upper[WRITE[0]] & 1, int(rows[PIN[0]][29]),
                        early, flag, first, stable)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for v in (0, 1):
        print(*replay(v, backend=args.backend))
    if args.diagnostic:
        for v, test in ((1, "sender"), (0, "pin"), (1, "pin")):
            print(*replay(v, test, args.backend))
