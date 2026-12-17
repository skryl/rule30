"""Autonomous phase-zero Pitch recurrence. Every slot restores its packet."""

from argparse import ArgumentParser

from research.drum.latch.drum_latch import PACKETS
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


O = (503273, 375229, 328065)
U = (389819, 484867, 447952)
V = (312126, 98978, 182520)
W = (459320, 409004, 110447)
E = (391525, 323819, 289602)
L = (382372, 379288, 518982)
COPY = (391056, 370499, 124142)
INVERT = (95822, 43347, 164335)
START = O + U + V + W
WAIT = E + L + U + V + W


def install(size, start, invert, slots, left="0", right="0"):
    """Build one row. The western commands do not depend on start."""
    if size < 1 or start not in (0, 1) or invert not in (0, 1) or slots < 1:
        raise ValueError("expected positive size and slots, binary start and invert")
    commands = START + WAIT*(4*size-1) + (INVERT if invert else COPY)
    tape = strip(commands*slots)
    seed = 1250 + 8*start
    return Row(tape + f"{seed:012b}"[::-1], -4-len(tape), left, right)


def replay(size, start, invert, slots, backend="auto", left="0", right="0"):
    """Check all physical blocks and each one-lamp intervention in isolation."""
    row = install(size, start, invert, slots, left, right)
    width = 20*size
    count = slots*width
    cells = [(39*k, -4-18*k, 12) for k in range(count+1)]
    lamps = [(39*k+8, -1-18*k, 1) for k in range(count)]
    windows = sorted(cells + lamps)
    name, labels = sample(row, windows, backend)
    raw = {loc: int(bits[::-1], 2) for loc, bits in zip(windows, labels)}
    phases = [PACKETS.index(raw[p] >> 4) for p in cells]
    boundaries = cells[::width]
    bits = [raw[p] >> 3 & 1 for p in boundaries]
    for r, p in enumerate(boundaries):
        if raw[p] != 1250 + 8*(start ^ (invert & r)):
            raise AssertionError(("packet or pin mismatch", r, p))
    for k in range(count):
        r, i = divmod(k, width)
        pin = raw[cells[k]] >> 3 & 1
        if pin != (bits[r] if i == 0 else 0):
            raise AssertionError(("pin mismatch", k))
        if i == width-1:  # custom closing block, already checked above
            continue
        if raw[lamps[k]] != (not pin and phases[k] == 4):
            raise AssertionError(("lamp mismatch", k))
        nxt = (0, 1, 4, 3, 2)[phases[k]] if pin else (phases[k]+3) % 5
        if phases[k+1] != nxt:
            raise AssertionError(("phase mismatch", k))
        if i < 15*size and i % 5 in (2, 4):
            if raw[lamps[k]] != (bits[r] and i % 5 == 4):
                raise AssertionError(("Pitch sample mismatch", k))
    trials = 0
    for r in range(slots):
        for i in range(4, width-1, 5):
            lamp = lamps[r*width+i]
            _, changed = sample(row, boundaries[r+1:], backend, flip=lamp[:2])
            for p, value in zip(boundaries[r+1:], changed):
                if int(value[::-1], 2) != raw[p] ^ 8:
                    raise AssertionError(("single lamp did not reverse next pins", lamp, p))
            trials += 1
    return name, count, bits, trials


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=6)
    parser.add_argument("--slots", type=int, default=3)
    parser.add_argument("--start", type=int, choices=(0, 1), default=0)
    parser.add_argument("--invert", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("backend, blocks, boundary bits, independent single-flip trials")
    print(replay(args.size, args.start, args.invert, args.slots, args.backend))
