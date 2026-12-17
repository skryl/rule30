"""An 18-tick stationary receiver with three physical delivery slots.

An ordinary run is silent forever. A diagnostic high at any eligible
contact sets the latch permanently. No pulse source is simulated here.
"""
from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row, binary

CONTACTS = ((3, 1), (7, 1), (9, 3))
FILM = ("001010101010101000", "001000000010100010",
        "001010100010100010", "001010101010100010", "100000000010100010")


@cache
def clock():
    a, b = 0x35dfd, 0
    west = []
    for k in range(8390):
        if k == 20:
            pivot = a, b
        west.append(str(a & 1))
        a, b = ((a >> 1) | ((a & 1) << 17)) ^ (a | b), a
    if (a, b) != pivot:
        raise AssertionError("western period did not close")
    return "".join(west)


def install(suffix=""):
    w = clock()
    return Row(w[:20][::-1]+bits(0x2aa, 10)+binary(suffix), -20, w[20:])


def replay(slots, suffix="", backend="auto"):
    if any(d not in range(8) for d in slots):
        raise ValueError("each request is a three-bit mask")
    slots = list(slots)+[0, 0]
    checks = {}
    change = None
    held = False
    trace = ""
    for k, d in enumerate(slots):
        base = 18*k
        checks[base, -18, 18] = bits(0x31b12, 18)
        checks[base, 0, 10] = bits(0x3ad if held else 0x2aa, 10)
        trace += FILM[4 if held else (d & -d).bit_length()]
        for i, (t, j) in enumerate(CONTACTS):
            checks[base+t, j, 1] = str(int(held))
            if d >> i & 1:
                if not held:
                    change = (base+t, j)
                held = True
    checks[len(trace), 0, 10] = bits(0x3ad if held else 0x2aa, 10)
    windows = sorted([*checks, *((t, 0, 1) for t in range(len(trace)))])
    name, values = sample(install(suffix), windows, backend, flip=change)
    column = []
    for key, word in zip(windows, values):
        if key[1:] == (0, 1):
            column.append(word)
        elif checks[key] != word:
            raise AssertionError((key, word, checks[key]))
    record = "".join(column)
    if record != trace or ("000000" in record) != held:
        raise AssertionError("clock or latch mismatch")
    return name, change, record.find("000000") if held else None


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("masks", nargs="?", default="0000224")
    cli.add_argument("--wait", type=int, default=0)
    cli.add_argument("--suffix", default="")
    args = cli.parse_args()
    print(replay([0]*args.wait+list(map(int, args.masks)), args.suffix))
