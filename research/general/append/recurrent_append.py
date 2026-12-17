"""Autonomous allocation after a finite sequence of two-pass writes.

Replay the active contacts. Between fresh pairs this demonstration
uses 132 turns. The separate growing-storage theorem uses much longer
waits to align all previous outputs.
"""
import argparse
from dataclasses import dataclass

from research.general.recurrent.recurrent import _evolve
from research.general.dual_tape.recurrent_dual import replay, seed

CODES = {"0": "01", "1": "00", "_": "11", "|": "10"}
NAMES = {v: k for k, v in CODES.items()}
EDITS = ("selector", "first-low", "first-high", "low", "high")


def encode(word, controls=None):
    """Compile the input symbols and an end marker for NAND inputs 11."""
    if set(word) - {"0", "1", "_"}:
        raise ValueError("use 0, 1 and _ for the input")
    if controls is None:
        controls = "0" * (len(word)+1)
    if set(controls) - {"0", "1"} or len(controls) != len(word)+1:
        raise ValueError("one selector is needed per input symbol and marker")
    g = 0
    out = []
    for symbol, control in zip(word+"|", controls):
        c = int(control)
        a, b = map(int, CODES[symbol])
        out.append(f"{a^g^c}{b^g^c}{c}")
        g = a
    return tuple(out)


def decode(pair):
    return NAMES["".join(map(str, pair))]


@dataclass(frozen=True)
class Allocation:
    i: int
    tick: int
    low_site: int
    high_site: int
    loaded: tuple[int, int]
    gate: int
    first: tuple[int, int]
    second: tuple[int, int]
    receiver: int


def allocations(row, loaded, count, edit=None):
    """Read all reported values directly from one finite Rule 30 cone."""
    if count < 0 or loaded < 0:
        raise ValueError("counts must be nonnegative")
    if edit is not None and (not 0 <= edit[0] < count or edit[1] not in EDITS):
        raise ValueError("invalid comparison")
    n = 32+96*loaded
    last = n+132*count
    lo, hi = -19*last, 7*last+76
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    z = _evolve(z, 13*n)
    for i in range(count):
        j = -19*n-lo
        tick, low, high = (327, -404, -387) if i % 2 else (1139, -1591, -1569)

        def read_pair(bits):
            return (bits >> (j+low) & 1, bits >> (j+high) & 1)

        initial = read_pair(z)
        z = _evolve(z, 4)
        if edit == (i, "selector"):
            z ^= 1 << (j+68)
        g = z >> (j+68) & 1
        z = _evolve(z, tick-5)
        if edit == (i, "first-low"):
            z ^= 1 << (j+low)
        if edit == (i, "first-high"):
            z ^= 1 << (j+high)
        before = read_pair(z)
        z = _evolve(z, 1)
        if edit == (i, "low"):
            z ^= 1 << (j+low)
        if edit == (i, "high"):
            z ^= 1 << (j+high)
        after = read_pair(z)
        z = _evolve(z, 13*132-tick)
        receiver = _evolve(z, 4) >> (j-19*132+68) & 1
        yield Allocation(i, 13*n+tick, low-6*n+tick, high-6*n+tick,
                         initial, g, before, after, receiver)
        n += 132


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="", help="data symbols 0, 1 and _")
    parser.add_argument("--count", type=int, default=6)
    parser.add_argument("--controls", help="second-pass selector bits, including the marker")
    parser.add_argument("--edit", nargs=2, metavar=("INDEX", "SITE"),
                        help="change selector, first-low, first-high, low or high once")
    args = parser.parse_args()
    code = encode(args.word, args.controls)
    flip = None if args.edit is None else (int(args.edit[0]), args.edit[1])
    source = seed(code, 1, 1)
    written = "".join(decode(q.second) for q in replay(source, len(code)))
    print("Stored", written)
    print(" i    tick     low    high   preload  gate  first  second  next")
    for r in allocations(source, len(code), args.count, flip):
        written += decode(r.second)
        print(f"{r.i:2} {r.tick:7} {r.low_site:7} {r.high_site:7}"
              f"        {r.loaded[0]}{r.loaded[1]}     {r.gate}     {r.first[0]}{r.first[1]}"
              f"      {r.second[0]}{r.second[1]}     {r.receiver}")
    print("In write order", written)
