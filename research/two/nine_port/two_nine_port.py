"""Run two trits from four literal cells on a single Rule 30 row."""
import argparse

from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two.five_device_stream.two_five_device_stream import _supply
from research.two.nine.two_nine import codes, compile_map, read
from research.two.nine_pair.two_nine_pair import LABELS, keys

PINS = (2, 5, 7, 4)
LOADER = (332238, 288470, 288470)


def payload(x, y):
    """Little-endian input bits on an otherwise fixed 13-site pattern."""
    if any(type(a) is not int or a not in range(3) for a in (x, y)):
        raise ValueError("expected two trits")
    return 4936 + 4*(x % 2) + 32*(x//2) + 128*(y % 2) + 16*(y//2)


def prefix(parts, x, y, backend="auto"):
    """Install the loader and groups of keys, returning row and read windows."""
    data = payload(x, y)
    tape = list(LOADER)
    windows = [(39, -18, 14)]
    for part in parts:
        tape.extend(codes(part))
        windows.append((13*len(tape), -6*len(tape), 14))
    west = _supply(tuple(tape), backend)
    return Row(west + f"{data:013b}"[::-1], -len(west)), windows


def table(outputs):
    """Compile a map in x + 3*y order. Rearrange inputs and outputs once."""
    outputs = tuple(outputs)
    if len(outputs) != 9 or any(type(s) is not int or s not in range(9) for s in outputs):
        raise ValueError("expected nine values in the range 0 through 8")
    return compile_map(LABELS[outputs[LABELS.index(i)]] for i in range(9))


def decode(word):
    s = LABELS.index(read(packed(word)))
    return s % 3, s//3


def replay(parts, x, y, backend="auto"):
    """Read the installed input and each subsequent result from the actual orbit."""
    row, windows = prefix(parts, x, y, backend)
    return [decode(w) for w in sample(row, windows, backend)[1]]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("x", type=int, choices=range(3))
    p.add_argument("y", type=int, choices=range(3))
    p.add_argument("program", nargs="*", help="e.g. move move branch swap inc.Y")
    args = p.parse_args()
    seq = args.program or ["move", "move", "branch", "swap", "inc.Y"]
    try:
        parts = [keys(op.removesuffix(".Y"), op.endswith(".Y")) for op in seq]
    except ValueError as ex:
        p.error(str(ex))
    for i, ((x, y), label) in enumerate(zip(replay(parts, args.x, args.y), ["load"]+seq)):
        print(f"{39+559*i:5d}  {-18-258*i:5d}  {label:12s}  X={x} Y={y}")


if __name__ == "__main__":
    main()
