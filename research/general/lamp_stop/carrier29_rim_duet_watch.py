"""The first moving 11-ray word marks the actual end of an old Duet loop."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_bridge as b
from research.general.lamp_stop import carrier29_rim_duet_loop as loop
from research.general.lamp_stop.carrier29_rim_duet_tap import Entry, pulse
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row, binary

MARKER = "10010111001"
RAY = 2+9717
BANK = Banks("0", "1")


class Report(NamedTuple):
    engine: str
    first: int
    moving: tuple[tuple[int, int], ...]
    probes: tuple[Entry, ...]


def operand(bits):
    """The only variable slots are literal copies of the source word."""
    slots = 406*(8*(len(bits)//7)+2)
    return (binary(bits)*128).ljust(slots, "0")


@lru_cache(maxsize=4)
def material(bank, steps):
    if steps <= 0:
        raise ValueError("install at least one bank")
    payload = ""
    for i in reversed(range(steps)):
        payload = b._bank(bank, payload, False)
        payload = b._undo(payload, 26, b.LEAD, False)+b.PLATE
        payload = b._sensor(payload, int(i == 0), False)
    return b._undo(payload, 23, 6, False)


def board(bits, steps=1, bank=BANK):
    """A finite slice of an infinite supply with a six-tick startup."""
    src = b.q.counter.board(operand(bits))
    patch = material(bank, steps)
    return Row(patch+src.data, -1-len(patch), "0", src.right)


def checkpoint(length, weight):
    return 427*(length//7)+106+weight


def date(length, weight):
    return 6929+464*(8*checkpoint(length, weight)+6)


def observe(bits, steps=1, bank=BANK, *, edit=False, toggle=None, backend="auto"):
    """Scan the entire moving line through every possible first hit.

    The probes use all possible release times for this length. The edit
    option reverses the later high. A toggle plants or erases the marker
    at an earlier appointment by flipping its sole distinguishing cell.
    """
    row = board(bits, steps, bank)
    length = len(bits)
    last = date(length, length)
    engine, hits = rays(row, MARKER, last, backend, site=-RAY-10)
    if not hits:
        raise AssertionError("absent moving word")
    first = hits[0]
    change = (first+7, first+7-RAY-10) if edit else None
    cutoff = first
    if toggle is not None:
        if edit or toggle < 0 or date(length, toggle) > first:
            raise ValueError("toggle one candidate up to the actual release, without a high edit")
        cutoff = date(length, toggle)
        change = cutoff, cutoff-RAY
    contacts = tuple((6936+i*loop.ticks(bank), 6936+i*loop.ticks(bank)-RAY-10-i*loop.width(bank), 1)
                     for i in range(steps) if 6936+i*loop.ticks(bank) <= last)
    moments = tuple(date(length, j)+7 for j in range(length+1))
    windows = sorted([*contacts, *((t-7, t-7-RAY-10, 11) for t in moments),
                      *((t+k, t+k-RAY-14, 6) for t in moments for k in range(3))])
    other, data = sample(row, windows, backend, flip=change)
    if engine != other:
        raise AssertionError("engine changed between scans")
    seen = dict(zip(windows, data, strict=True))
    earlier = []
    for t in moments:
        if t > cutoff+7:
            break
        label = seen[t-7, t-7-RAY-10, 11]
        if int(label, 2) != 1208+(t-7 == first):
            raise AssertionError("unexpected old label")
        x, y, z = (seen[t+k, t+k-RAY-14, 6] for k in range(3))
        earlier.append(Entry((t-6936)//464, t, int(x[4]), int(x[2:4], 2),
                             int(y[2:4], 2), int(y[:2], 2), int(z[:2], 2)))
    return Report(engine, first, tuple((w[0], int(seen[w])) for w in contacts if w[0] <= cutoff), tuple(earlier))


def check(report, bits, bank=BANK, *, edit=False, toggle=None):
    weight = bits.count("1")
    if report.first != date(len(bits), weight):
        raise AssertionError("wrong first moving detection")
    count = 8*checkpoint(len(bits), weight)+6
    for _, high in report.moving:
        if high != int(count > 0):
            raise AssertionError("moving sign mismatch")
        count = (bank.positive if high else bank.zero).count("1")
    if len(report.probes) != (weight if toggle is None else toggle)+1:
        raise AssertionError("wrong number of old probes")
    for j, probe in enumerate(report.probes):
        i = checkpoint(len(bits), j)
        high = int(j < weight) ^ (j == toggle)
        bit = high ^ (edit and j == weight)
        second = 2*int(i % 2 == 0)
        expected = Entry(8*i+6, date(len(bits), j)+7, high, 0, pulse(bit, 0),
                         second, pulse(bit, second))
        if probe != expected:
            raise AssertionError((probe, expected))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--steps", type=int, default=1)
    parser.add_argument("--edit", action="store_true", help="invert the high bit seven ticks after the first hit")
    parser.add_argument("--toggle", type=int, help="plant or erase the marker at this candidate weight")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    report = observe(args.bits, args.steps, edit=args.edit, toggle=args.toggle, backend=args.backend)
    check(report, args.bits, edit=args.edit, toggle=args.toggle)
    print(report.engine, "first moving hit", report.first)
    for tick, high in report.moving:
        print("moving high", high, "tick", tick)
    for probe in report.probes:
        print("old", probe)


if __name__ == "__main__":
    main()
