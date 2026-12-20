"""Replay a second phase choice made by Rule 30 on one orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_wave import TAPS, TILE
from research.hidden_tile.overview.hidden_tile import _phase


@dataclass(frozen=True)
class Gate:
    width: int
    pattern: int
    control: int
    early: int

    @property
    def ray(self):
        return -78-self.width


GATES = {
    "pivot": Gate(168, 0x9E2BC54B884630E213DEE0B4D471B9D6B26E75AC9B, 113, 222),
    "and": Gate(194, 0x278AF1B9D6BC543884632EAD3DEE0B4D471B9D6B26E75AC9B, 101, 256),
    "or": Gate(194, 0x10DAF150E213DEE0B4F7B294FD2CA53F471B9D6B26E75AC9B, 127, 239),
}


def install(gate, a, b, word=""):
    """Independent A and B switches and a common zero right background."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("two binary inputs required")
    data = "".join(TILE[0] + 2*TILE[int(c)] for c in reversed(binary(word)))
    middle = gate.pattern | (b << gate.control)
    header = 0x16D59D6326E75AC9B9D6B26E75AC9B | (a << 91)
    seed = data + f"{middle:0{gate.width}b}"[::-1] + f"{header:0122b}"[::-1]
    return Row(seed, gate.ray-len(data), TILE[0][::-1], "0")


def trace(gate, a, b, word="", backend="auto", *, flip=False):
    """Find the first break from the idle pair on each ray, plus the pivot cell."""
    row = install(gate, a, b, word)
    rays = (-78, gate.ray)
    limits = (95, gate.early+26)
    scans = [(t, ray+t, 2) for ray, limit in zip(rays, limits) for t in range(limit+1)]
    site = (155, 0, 1)
    windows = sorted(scans+[site])
    name, bits = sample(row, windows, backend, flip=(155, 0) if flip else None)
    cells = dict(zip(windows, bits, strict=True))
    breaks = []
    for ray, limit in zip(rays, limits):
        for t in range(limit+1):
            actual = cells[t, ray+t, 2]
            expected = f"{_phase(0, (50+t)%17) & 3:02b}"[::-1]
            if actual != expected:
                breaks.append((t, expected, actual))
                break
        else:
            raise AssertionError("no clock break in the certified interval")
    return name, cells[site], breaks


def panels(gate, a, b, word, backend="auto", *, flip=False):
    """Read sixteen fixed functions per following symbol, using no timing input."""
    row = install(gate, a, b, word)
    if not word:
        raise ValueError("at least one symbol required")
    x = gate.ray+gate.early+9
    t = gate.early+11
    windows = [(t+68*n+d, x-3-10*n, 5) for n in range(len(word)) for d in range(8)]
    name, fields = sample(row, windows, backend, flip=(155, 0) if flip else None)
    readings = ["".join(fields[8*n+dt-80][dx+3] for dt, dx in TAPS) for n in range(len(word))]
    return name, readings


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("word")
    parser.add_argument("--gate", choices=GATES, default="pivot")
    parser.add_argument("--flip", action="store_true", help="diagnostic only, invert site 0 at tick 155")
    args = parser.parse_args()
    if args.flip and args.gate != "pivot":
        parser.error("--flip is certified for the pivot only")
    gate = GATES[args.gate]
    inputs = gate, args.a, args.b, args.word
    name, cell, changes = trace(*inputs, flip=args.flip)
    print(name, "diagnostic flip" if args.flip else "ordinary orbit")
    if args.gate == "pivot":
        print(f"site 0 at tick 155 reads {cell}")
    for ray, (t, idle, value) in zip((-78, gate.ray), changes):
        print(f"ray {ray} first breaks at tick {t}, idle {idle}, observed {value}")
    for n, row in enumerate(panels(*inputs, flip=args.flip)[1]):
        print(f"tick {gate.early+11+68*n:5d}  symbol {args.word[n]}  carry {row[1]}  sum {row[6]}")
