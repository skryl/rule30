"""Two simultaneous guard schedules with a one-cell route selector."""
from argparse import ArgumentParser

from research.queue_dial.solo import queue_dial_solo as solo
from research.queue_dial.tri.queue_dial_tri import MASKS, source
from research.watch_head_canal.needle.watch_head_canal_needle import age

DELAY = 86016
HEAD = 1 << 34
UPPER = (0x35F6F5EE5144D13, 0x35F6F5EE5166FE2, 0x35F6F5EE5144D5A, 0x35F6F5EE5166FA0)
MIDDLE = (0x1690, 0x17CA, 0x1720, 0x80A, 0x1C73, 0x1201, 0xFE5, 0x1E8)
LOWER = ((1, 3), (13, 14), (4, 6), (4, 7), (9, 11), (11, 9), (13, 15), (5, 7))
STEADY = {
    (UPPER[i % 4] << 17 | MIDDLE[i] << 4 | q) & solo.CARE
    for i in range(8) for q in LOWER[i]
}
CORRECTION = {
    w & (solo.CARE >> 17)
    for w in (0x35F6F5EE5175302, 0x35F6F5EE5153384, 0x35F6F5EE5175366, 0x35F6F5EE51533CB)
}


def guards(z):
    masked = z & solo.CARE
    return masked in solo.GUARD, masked in STEADY or masked >> 17 in CORRECTION


def detector(z):
    early, late = guards(z)
    a, b, d, route = (z >> i & 1 for i in (17, 23, 33, 34))
    if route:
        return early, early and not (a and b)
    return late, late and bool((a ^ d) & b)


def record(t, z):
    return t, *guards(z), int(bool(z & HEAD)), *detector(z)


def expected(mask):
    a, b, c = map(int, mask)
    return [(0, True, False, c, c, c and (a or b)),
            (DELAY, False, True, c, 1-c, (1-c) and a and b)]


def diagnostic(z, mask):
    """Start at the command-8 contact and compare both physical continuations."""
    for edit in (0, 1):
        q = z ^ (HEAD * edit)
        seen = []
        for t in range(DELAY+1):
            if any(guards(q)):
                seen.append(record(t, q))
            q ^= q >> 1 | q >> 2
        alternative = mask[:2]+str(int(mask[-1]) ^ edit)
        if seen != expected(alternative):
            raise AssertionError((mask, edit, seen))
        if any(r[-1] for r in seen) != (source(alternative).halt is not None):
            raise AssertionError((mask, edit, "verdict"))


def contacts(mask):
    a, b, c = map(int, mask)
    return [z | (1-a) << 17 | (1-b) << 23 | c << 34
            for z, label in solo.GUARD.items() if mask == label]


def scan(mask):
    """Replay one complete period, starting at installation with no edits."""
    initial = z = solo.encode(mask)
    run = source(mask)
    date = 112*(age(8, run.generated)-age(0, run.tape))
    records = []
    for t in range(2*solo.PERIOD):
        if any(guards(z)):
            records.append(record(t % solo.PERIOD - date, z))
        z ^= z >> 1 | z >> 2
    if z != initial or records != expected(mask)*2:
        raise AssertionError((mask, records))
    return records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("masks", nargs="*", help="three-bit masks, defaults to all eight")
    parser.add_argument("--full", action="store_true", help="step 2^27 ticks per input")
    args = parser.parse_args()
    for mask in args.masks or MASKS:
        for word in contacts(mask):
            diagnostic(word, mask)
        print(mask, expected(mask), flush=True)
        if args.full:
            print(scan(mask), flush=True)
