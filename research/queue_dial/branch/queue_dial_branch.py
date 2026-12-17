"""Observe the first generated one, with a single masked test on the Solo board."""
from argparse import ArgumentParser

from research.queue_dial.solo import queue_dial_solo as solo
from research.queue_dial.tri.queue_dial_tri import MASKS, TABLE, source
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

PINS = (17, 23, 33, 34)
CARE = solo.CARE ^ (1 << 33)
UPPER = (0x35F6F5EE5144D13, 0x35F6F5EE5D3A6C3, 0x35F6F5EE5144D5A, 0x35F6F5EE5D3A6BD)
MIDDLE = (0x1690, 0xAE3, 0x1720, 0x1851, 0x1C73, 0x124A, 0xFE5, 0x796)
LOWER = ((1, 3), (5, 7), (4, 6), (8, 10), (9, 11), (13, 15), (13, 15), (8, 10))
GUARD = {
    ((UPPER[i % 4] << 17 | MIDDLE[i] << 4 | q) & CARE): m
    for i, m in enumerate(MASKS) for q in LOWER[i]
}


def alarm(z):
    """All arguments to this detector are current cell values."""
    return z & CARE in GUARD and bool(((z >> 17 & z >> 23) ^ z >> 33) & 1)


def pins(z):
    return tuple(z >> i & 1 for i in PINS)


def target(mask):
    """Find the first generated one in the actual cyclic tag trace."""
    run = source(mask)
    n = len(run.tape)
    j, tape = n, run.generated
    while tape[0] != "1":
        tape = tape[1:]
        j += 1
    if not TABLE[j % len(TABLE)]:
        raise AssertionError("empty appendant")
    return j, 112*(age(j, tape)-age(0, run.tape))


def relay(mask):
    """Advance both complete Solo contact words to the first generated one."""
    run = source(mask)
    _, date = target(mask)
    delay = date-112*(age(8, run.generated)-age(0, run.tape))
    a, b, c = map(int, mask)
    records = []
    for z, m in solo.GUARD.items():
        if m != mask:
            continue
        start = z | (1-a) << 17 | (1-b) << 23 | c << 34
        if (start & CARE in GUARD) != bool(c):
            raise AssertionError(("early", mask))
        end = walk(start, delay)
        if GUARD.get(end & CARE) != mask or alarm(end) != (run.halt is not None):
            raise AssertionError(("gate", mask))
        if pins(end) != (1-a if c else 1-(a ^ b), b ^ c, c, c):
            raise AssertionError(("taps", mask))
        records.append(end)
    return records


def scan(mask):
    """Optional independent full-period check with the packed recurrence."""
    z = initial = solo.encode(mask)
    records = []
    for t in range(2*solo.PERIOD):
        if z & CARE in GUARD:
            records.append((t, z))
        z ^= z >> 1 | z >> 2
    _, date = target(mask)
    if z != initial or [t for t, _ in records] != [date, date+solo.PERIOD]:
        raise AssertionError(("time", mask, records))
    if sorted(w for _, w in records) != sorted(relay(mask)):
        raise AssertionError(("payload", mask, records))
    return records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("masks", nargs="*", help="three-bit masks, defaults to all eight")
    parser.add_argument("--full", action="store_true", help="step 2^27 ticks per input")
    args = parser.parse_args()
    for mask in args.masks or MASKS:
        print(mask, target(mask), pins(relay(mask)[0]), flush=True)
        if args.full:
            print(scan(mask), flush=True)
