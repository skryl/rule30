"""Packed replay of the self-delimiting and paired period-five experiments.

No letters or source transitions are supplied to the arbitrary-word observer.
The paired experiment instead takes a known number of physical pairs.
"""
from argparse import ArgumentParser

from research.track.spool.track_spool import X, epoch
from research.track.spool.window import ANCHOR, Row, observe, tick

PITCH = 6000


def place(bits, *, fenced, horizon=750):
    """Install each cold bit via one high removal and one high addition."""
    if any(b not in "01" for b in bits):
        raise ValueError("Expected binary letters.")
    lo = -horizon - 900
    size = ANCHOR + PITCH * len(bits) + 1250 + 2 * horizon - lo
    phase = sum(int((ANCHOR - lo - i) % 5 < 3) << i for i in range(5))
    packed = phase * (((1 << (5 * ((size + 4) // 5))) - 1) // 31)
    row = Row(lo, size, packed & ((1 << size) - 1))
    for i, b in enumerate(bits):
        if b == "0":
            j = ANCHOR + i * PITCH
            row = row.set(j - 2, 0).set(j + 2, 1)
    if fenced:
        row = row.set(ANCHOR + len(bits) * PITCH + 1201, 1)
    return row


def width(row, now):
    """Read until the first high. Out-of-cone access raises an error."""
    n = 0
    while not row[ANCHOR + PITCH * n + 1201 + now]:
        n += 1
    return n


def arbitrary(row, k, y):
    """Observe one current row. The width is measured from that row."""
    if k not in (0, 1):
        raise ValueError("The arbitrary-word proof ends at Y of turn 1.")
    now = tick(k, y)
    n = width(row, now)
    phase_four = (k == 0 or n % 2 == 0)
    offset = (4 * y if phase_four else 1)
    cursor = row[ANCHOR + now + 1000 + offset] if n else row[ANCHOR + 1201 + now]
    words = []
    for i in range(0 if k == 0 else 1, n, 1 if k == 0 else 2):
        tape, _ = observe(row, k, y, ANCHOR + i * PITCH)
        if not k:
            tape = tape[12 if y else 8:]
        elif y and not phase_four:
            tape = tape[:12] + tape[36:48] + tape[48:60] + tape[84:96]
        words.append(tape)
    return "".join(words), 4 * cursor


def paired(row, count, k, y):
    """Observe the duplicated input lanes. The count is explicitly supplied."""
    words = []
    phase = 4
    for i in range(2 * count):
        z = ANCHOR + i * PITCH
        taps = {-211: 300, -215: 305} if k == 2 and i % 2 else None
        tape, value = observe(row, k, y, z, taps=taps)
        words.append(tape)
        if i == (1 if k == 2 else 0):
            phase = value
    return "".join(words), phase


def trial(bits, *, duplicate=False):
    encoded = "".join(b * 2 for b in bits) if duplicate else bits
    source = "".join("0" + b for b in encoded) if duplicate else bits
    row = place(encoded, fenced=not duplicate)
    expected = "".join(X[int(b)] for b in source), 4
    previous = 0
    for e in range(5 if duplicate else 4):
        k, y = divmod(e, 2)
        t = tick(k, y)
        row = row.run(t - previous)
        got = paired(row, len(bits), k, y) if duplicate else arbitrary(row, k, y)
        if got != expected:
            raise AssertionError((bits, duplicate, e, got, expected))
        yield t, got
        expected = epoch(*expected)
        previous = t


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", type=str)
    parser.add_argument("--duplicate", action="store_true")
    args = parser.parse_args()
    for t, (tape, phase) in trial(args.bits, duplicate=args.duplicate):
        print(f"tick {t:3}   phase {phase}   {len(tape):5} bits")


if __name__ == "__main__":
    main()
