"""A one-site Bell receiver with explicitly supplied records.

A single requested initial cell uses a finite prefix of the source.
The location of the entire patch is not known without finding the mark.
Use --full on a small single launch to replay every tick from the patch.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell.bridge.compass_bell_bridge import FOUR, time
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CARRIER = f"{0xc91c7dca61a2e02eb3a227a4d62db9e44360574ff4d08f7656c60c5396ef17ea6:0260b}"[::-1]
WALL = Row("", 0, CARRIER[::-1], CARRIER)


@dataclass(frozen=True)
class Entry:
    table: Target
    payload: int
    slot: int
    tape: str

    @property
    def stamp(self):
        return time(self.table, self.payload, self.slot, self.tape)//32

    @property
    def age(self):
        return 160*self.stamp

    @property
    def pin(self):
        return 228+2*self.age

    @property
    def receipt(self):
        return self.pin-2

    @property
    def head(self):
        return int(self.tape[:1] == "1")

    @property
    def hot(self):
        return self.table.armed(self.slot) and bool(self.head)


def records(p, tape, count, payload=0):
    """Read at most count cyclic tag entries, ending at the first mark."""
    if count < 0:
        raise ValueError("negative count")
    if not count:
        return
    for j, (phase, w) in enumerate(p.program.states(tape, count-1)):
        entry = Entry(p, payload, j, w)
        if phase != j % p.size:
            raise AssertionError("wrong phase")
        yield entry
        if entry.hot:
            break


def cell(p, tape, i, payload=0):
    """Query only i. No scan for the complete finite support."""
    if i < 228:
        return WALL[i]
    for a in records(p, tape, (i.bit_length()-1)//6+1, payload):
        if i == a.pin:
            return a.head
    return WALL[i]


def changes(entries):
    result = {}
    for a in entries:
        if a.head != WALL[a.pin]:
            result[a.pin] = a.head
    return result


def ribbon(start):
    k = start % 260
    return CARRIER[k:]+CARRIER[:k]


def single(pin, bit, phase=0, suffix=None):
    """Supply a literal at the pin, with optional arbitrary higher bits."""
    left = ribbon(pin+phase)[::-1]
    right = ribbon(pin+1+phase) if suffix is None else suffix
    return Row(str(int(bit)), pin, left, right)


def first(station):
    """First completion tick of 0???0?00 at one cell."""
    return next((t for t in range(7, len(station))
                 if all(station[t-i] == "0" for i in (7, 3, 1, 0))), None)


def flight(a, bit, backend="auto", suffix=None):
    """Start at the launch itself. Only the westward corridor is required."""
    q = a.age+228
    row = single(q, bit, 105*a.age, suffix)
    ticks = q-2
    windows = [(0, q-2, 3), (1, q-1, 1)]
    windows.extend((t, 2, 1) for t in range(ticks-7, ticks+1))
    device, (inputs, gate, *station) = sample(row, windows, backend)
    if first(station) != (7 if a.hot and bit else None):
        raise AssertionError((a, "unexpected local alarm", station))
    if station[-1] != str(int(a.hot and not bit)):
        raise AssertionError((a, "incorrect arrival", station))
    return device, inputs, gate, "".join(station)


def reduced(a, bit, backend="auto"):
    """Reduce the launch phase and duration together by the proved periods."""
    j = a.stamp % 13+13
    age = 160*j
    q = 2*age+228
    row = single(q, bit)
    windows = [(age, age+226, 3), (age+1, age+227, 1)]
    windows.extend((t, 2, 1) for t in range(q-9, q-1))
    device, (inputs, gate, *station) = sample(row, windows, backend)
    if gate != station[-1] or gate != str(int(a.hot and not bit)):
        raise AssertionError((a, bit, gate, station))
    if first(station) != (7 if a.hot and bit else None):
        raise AssertionError((a, "wrong reduced trace", station))
    return device, inputs, gate, "".join(station)


def full(a, backend="auto"):
    """Check all samples from tick zero until the contact, without phase reduction."""
    row = single(a.pin, a.head)
    windows = [(t, 2, 1) for t in range(a.receipt+1)]
    windows.extend(((a.age, a.age+226, 3), (a.age+1, a.age+227, 1)))
    windows.sort()
    device, raw = sample(row, windows, backend)
    station = [v for (_, i, _), v in zip(windows, raw, strict=True) if i == 2]
    inputs, gate = [v for (_, i, _), v in zip(windows, raw, strict=True) if i != 2]
    if first(station) != (a.receipt if a.hot else None):
        raise AssertionError("wrong first alarm")
    result = device, inputs, gate, "".join(station[-8:])
    if result[1:] != reduced(a, a.head, backend)[1:]:
        raise AssertionError("full and reduced checks disagree")
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for target, n in ((Target(FOUR.program, 0), 1), (FOUR, 2)):
        supplied = list(records(target, "1", n))
        a = supplied[-1]
        print("Supplied records", len(supplied), "changed cells", changes(supplied))
        print("Gate tick", a.age+1, "alarm ends", a.receipt)
        print("Reduced orbit", reduced(a, a.head, args.backend))
        if args.full and n == 1:
            print("Complete first example", full(a, args.backend))
