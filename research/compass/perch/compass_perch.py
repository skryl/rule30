"""A pair of six-bit raw markers at a selected Queue tap."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.station.compass_queue_station import PANEL, bare, evolve, launch
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


TILE = 0x1295B641151D744CAA71B20559CC192A085FD16
WIDTH = 155
COLUMN = "100100"
ACROSS = "001111"


def bit(i):
    return (TILE >> (i % WIDTH)) & 1


def period(d):
    return "".join(str(bit(d+i)) for i in range(WIDTH))


def wait(phase):
    """Ticks until phase 44 reaches the first ray."""
    return 2*((44-phase)*139 % WIDTH)


def branch(phase, changed):
    """Forward update of a 632-cell corridor in the moving frame."""
    x = sum(bit(phase-i) << i for i in range(632)) ^ int(changed)
    x = evolve(x, wait(phase))
    column = ""
    for k in range(5, -1, -1):
        column += str((x >> k) & 1)
        if k:
            x = evolve(x, 1)
    return column, f"{x & 63:06b}"[::-1]


# A short replay uses a smaller verified guard for a single phase.
ADDRESS = 6
PHASE = 16
TOP = -PANEL.distance()
STOP = len(PANEL.header)


def calibration():
    bits = f"{bare(0):0{STOP-TOP}b}"[::-1]
    return Row(bits, TOP, period(PHASE-TOP+1))


def first_change():
    """Highest changed ray on a half-period at address 7."""
    x = int(cone(calibration(), -64, STOP)[::-1], 2)
    delta = evolve(x, PANEL.P << (ADDRESS+1)) ^ x
    if not delta:
        raise AssertionError("no change in test suffix")
    return delta.bit_length()-1-64


def install(value, backend="auto"):
    """Finite launch patch, with exactly the same tails for both bits."""
    if value not in (0, 1):
        raise ValueError("one binary bit required")
    stamp = PANEL.P*launch(ADDRESS, str(int(value)))
    b = TOP-1-2*stamp
    b -= (b-PHASE-29*(stamp//2)) % WIDTH
    start = b+1
    _, (patch,) = sample(calibration(), [(stamp, start+stamp, STOP-start)], backend)
    return stamp, Row(patch, start, period(0))


@dataclass(frozen=True)
class Record:
    value: int
    offset: int
    tick: int
    site: int
    column: str
    spatial: str

    @property
    def positive(self):
        return (self.column, self.spatial) == (COLUMN, ACROSS)


def replay(backend="auto"):
    """Sample two installed rows, and a later false positive on the zero row."""
    r = first_change()
    if r+15 >= TOP or wait(PHASE-r) != 0:
        raise AssertionError("short guard invalid")
    records = []
    for value in (1, 0):
        stamp, row = install(value, backend)
        for offset in ([0] if value else [0, 2 << ADDRESS]):
            t = PANEL.P*(offset+(3 << ADDRESS))
            site = r+t+5
            windows = [(t, r+t, 16)]
            windows.extend((t+i, site, 1) for i in range(6))
            windows.append((t+5, site, 6))
            name, data = sample(row, windows, backend)
            _, direct = sample(calibration(), [(s+stamp, j+stamp, w)
                                               for s, j, w in windows], backend)
            if data != direct:
                raise AssertionError("installation changed the sampled orbit")
            positive = bool(value or offset)
            if data[0] != "".join(str(bit(PHASE-r-i) ^ int(positive and i == 0))
                                  for i in range(16)):
                raise AssertionError("wrong incoming wall interval")
            event = Record(value, offset, t, site, "".join(data[1:7]), data[-1])
            if event.positive != positive:
                raise AssertionError(event)
            records.append(event)
    return name, records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    for d in range(WIDTH):
        if branch(d, True) != (COLUMN, ACROSS):
            raise AssertionError(d)
        a, b = branch(d, False)
        if a == COLUMN or b == ACROSS:
            raise AssertionError(d)
    print("Checked both branches at all 155 phases.")
    if args.replay:
        engine, reports = replay(args.backend)
        print(engine, "tap", first_change())
        for report in reports:
            print(report)
