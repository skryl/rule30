"""A direct six-sample halt detector on the Repeat program.

No appointed readout time and no inverse construction. The sole
input bit selects the normal two-input experiment. Independent
diagnostics can toggle any of three later generated head cells.
"""
from argparse import ArgumentParser
from itertools import product

from research.flare.first.flare_first import bit, step
from research.flare.tidepool.flare_tidepool import DRIVE, WEST
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LIVE = 0x8E05EC4C
DEAD = 0x9E05EC4C
TONE = "0000000000100101010101"
MARK = "101001"
LOCK = 374


def board(b):
    west = "".join(str(bit(134-i)) for i in range(143))
    return Row(WEST[:6]+f"{LIVE if b else DEAD:032b}"[::-1], 0, west)


def tap(k):
    """Locate the first changing bit in the east-moving suffix."""
    y = LIVE
    for _ in range(2**(k+1)):
        y = step(y)
    j = (LIVE ^ y).bit_length()-1
    if j < 0:
        raise ValueError("tap requires a longer western prefix")
    t = 9*(2**k-1)
    return t, 6+j+t


def alarm(trace):
    i = trace.find(MARK)
    return i+len(MARK)-1 if i >= 0 else None


def expected(b, f, g, h):
    return 68 if not b else 134 if f else 310 if g else 420 if h else None


def driven(z, phase):
    return step((z << 1) | int(DRIVE[phase % 11]))


def states():
    """Regenerate the oscillator's finite 36-site invariant."""
    mask = (1 << 36)-1
    x = LIVE
    for t in range(LOCK):
        if (x & 1) != int(TONE[t % 22]):
            raise AssertionError("premature phase change")
        x = driven(x, t)
    bands = [set() for _ in range(22)]
    frontier = {x & mask}
    t = 0
    while frontier:
        r = t % 22
        frontier -= bands[r]
        bands[r].update(frontier)
        if any((y & 1) != int(TONE[r]) for y in frontier):
            raise AssertionError("wrong output in oscillator invariant")
        frontier = {driven(y | (b << 36), r) & mask for y in frontier for b in range(2)}
        t += 1
    return bands


def trace(x, through, backend="auto", flips=()):
    name, s = sample(x, [(t, 6, 1) for t in range(through+1)], backend, flips=flips)
    return name, "".join(s)


def replay(backend="auto"):
    contacts = [tap(k) for k in (1, 2, 3)]
    name, readings = sample(board(True), [(t, i, 1) for t, i in contacts], backend)
    if readings != ["1"]*3:
        raise AssertionError("the three generated heads are not all high")
    for b, f, g, h in product((False, True), repeat=4):
        edits = [e for v, e in zip((f, g, h), contacts) if v]
        name, word = trace(board(b), 640, backend, edits)
        at = expected(b, f, g, h)
        other = next((j for j, c in enumerate(word) if c != TONE[j % 22]), None)
        if alarm(word) != at or other != at:
            raise AssertionError(("unexpected report", b, f, g, h, alarm(word), other))
        yield name, int(b), "".join(str(int(v)) for v in (f, g, h)), at


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("ordinary inputs differ at site 34")
    print("generated contacts", [tap(k) for k in (1, 2, 3)])
    print("oscillator states", sum(map(len, states())))
    for result in replay(args.backend):
        print(*result)
