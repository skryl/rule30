"""Execute an error-correcting one-bit program in a Rule 30 light cone."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import ADMIT, PERIOD, PIN, packet, tape
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PREVIEW = ADMIT - 10
TAP = PIN + 4
OPS = {"H": (0, 1), "X": (1, 0), "0": (0, 0), "1": (1, 1)}


def apply(program, bit):
    for op in program:
        bit = OPS[op][bit]
    return bit


def tables(program):
    """Align each stored value to the next output date before voting."""
    if not program or any(op not in OPS for op in program):
        raise ValueError("use H (hold), X (invert), 0 (clear) or 1 (set)")
    code = "HH"+program
    masks = []
    for k in range(len(program)):
        mask = 0
        for a, b, c in product((0, 1), repeat=3):
            votes = [apply(code[k+j:k+3], v) for j, v in enumerate((a, b, c))]
            mask |= int(sum(votes) >= 2) << (4*a+2*b+c)
        masks.append(mask)
    return tuple(masks)


@dataclass(frozen=True)
class Result:
    backend: str
    packets: tuple
    output: str
    expected: str
    protected: bool


def initial(bit, faults):
    return "".join(str(bit ^ (k in faults)) for k in (-3, -2, -1))


def replay(bit, program, flips=(), *, backend="auto", right="0"):
    """A nonnegative flip indexes a write. -3 to -1 change encoded slots."""
    masks = tables(program)
    flips = sorted(flips)
    if bit not in (0, 1) or len(set(flips)) != len(flips) or any(
            not -3 <= n < len(program) for n in flips):
        raise ValueError("bit must be binary and flip indices distinct and in range")
    protected = all(j-i >= 3 for i, j in zip(flips, flips[1:]))
    west = tape(masks, backend)
    digits = initial(bit, flips)
    row = Row(west+packet(int(digits, 2) ^ 4), -len(west), right=right)
    changes = [(PERIOD*n+ADMIT, PIN) for n in flips if n >= 0]
    windows = []
    for n in range(len(program)):
        t = PERIOD*n
        windows.extend([(t, 0, 11), (t+PREVIEW, TAP, 1), (t+ADMIT, PIN, 1)])
    windows.append((PERIOD*len(program), 0, 11))
    actual, data = sample(row, windows, backend, flips=changes)
    packets, outputs, expected = [], "", ""
    for n in range(len(program)+1):
        frame = data[3*n]
        if not frame.startswith(packet(int(digits, 2) ^ 4)):
            raise AssertionError(("return", n, frame, digits))
        packets.append(str(1-int(frame[4]))+frame[6:8])
        if n == len(program):
            break
        preview, admission = data[3*n+1:3*n+3]
        if preview != admission or int(preview) != masks[n] >> int(digits, 2) & 1:
            raise AssertionError(("generated bit", n, preview, admission))
        bit = OPS[program[n]][bit]
        outputs += preview
        expected += str(bit)
        digits = digits[1:]+str(int(admission) ^ (n in flips))
    if protected and outputs != expected:
        raise AssertionError(("prediction", outputs, expected))
    return Result(actual, tuple(packets), outputs, expected, protected)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bit", type=int, choices=(0, 1))
    p.add_argument("program", help="H holds, X inverts, 0 clears, 1 sets")
    p.add_argument("--flip", nargs="+", type=int, default=[],
                   help="zero-based writes to flip, or -3/-2/-1 for initial slots")
    p.add_argument("--backend", default="auto")
    p.add_argument("--right", default="0", help="periodic right background")
    args = p.parse_args()
    r = replay(args.bit, args.program, args.flip, backend=args.backend, right=args.right)
    print(r.backend, "within correction guarantee" if r.protected else "outside guarantee")
    print("read tick  before  op  x1188  flip x1184  after  expected")
    for n, op in enumerate(args.program):
        print(f"{PERIOD*n+PREVIEW:9}     {r.packets[n]}   {op}      {r.output[n]}"
              f"         {'yes' if n in args.flip else ' no'}    {r.packets[n+1]}"
              f"         {r.expected[n]}")


if __name__ == "__main__":
    main()
