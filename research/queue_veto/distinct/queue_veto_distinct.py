"""A generated moving head, its interior receipt and a later generated head.

The Lean result includes all ticks. The optional full scan covers every
prefix through the completion time of the first possible vertical 00.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.flare.pin.flare_pin import KEY, place
from research.flare.tidepool.flare_tidepool import DRIVE, install, prefix
from research.general.orbits.orbits import first, sample
from research.penta.needle.penta_needle import commands
from research.queue_veto.both.queue_veto_both import BITS, PROGRAM, source


OFFSET = (11, 9, 8, 6, 5, 3, 0)
EDITS = tuple(product(range(2), repeat=3))
DATE = 11723
PORT = place(DATE)
SPACER = "111100110100"
START = PORT + 2 + len(SPACER)
READS = ((519, START+5+519), (1826, PORT+730), (1927, START+3+1927))
DUE = DATE + 2*PORT - 3


def data(a, b):
    """Two independent inputs on disjoint sets of literal sites."""
    return 8115 ^ (3200*a) ^ (260*b)


def payload(a, b):
    return SPACER+f"{data(a, b):013b}"[::-1]


@lru_cache(maxsize=1)
def west():
    return prefix(DATE)


def board(a, b):
    return install(west(), payload(a, b))


def replay(a, b, backend="auto"):
    """Read the actual boot, writer masks, generated heads and queue phases."""
    x = board(a, b)
    visits = []
    seen = None

    def read(t, i):
        u = 7 + (t if t < 640 else t+(640 if seen else 1280))
        r = START+OFFSET[i]+u
        _, (v,) = sample(x, [(u, r, 1)], backend)
        visits.append((u, r, int(v)))
        return int(v)

    queue = f"{a}{1-a}{b}{1-b}"
    heads = []
    for k, _, extent, bit, app in commands(PROGRAM, 4, read):
        if extent != k+len(queue) or bit != int(queue[0]):
            raise AssertionError((k, extent, queue, bit))
        heads.append(visits[-1])
        queue = queue[1:] + app
        if k == 4:
            seen = bit
        if k == 5:
            break
    if heads[4:] != [(*READS[0], a), (*READS[2], b)]:
        raise AssertionError(heads)
    return heads, visits


def stationary(a, b, i, k, j):
    """Short independent replay on the driven half-line in source coordinates."""
    z = int(payload(a, b)[::-1], 2) << 2
    stimuli = {t: (site-PORT, bit, flip)
               for (t, site), bit, flip in zip(READS, (a, a ^ i, b), (i, k, j))}
    for t in range(DATE):
        if t in stimuli:
            at, bit, flip = stimuli[t]
            if (z >> at) & 1 != bit:
                raise AssertionError((a, b, i, k, j, t))
            z ^= flip << at
        z = ((z << 1) | int(DRIVE[t % 11])) ^ (z | (z >> 1))
    return z & 1


def check(a, b, i, k, j, backend="auto", full=False):
    """Actual installed row. Each diagnostic comes after observations on that tick."""
    x = board(a, b)
    changes = [r for r, flag in zip(READS, (i, k, j)) if flag]
    expected = int(not ((a ^ i ^ k) or (b ^ j)))
    name, values = sample(x, [(*r, 1) for r in READS]+[(DATE, PORT-9, 10)],
                          backend, flips=changes)
    if values != [str(a), str(a ^ i), str(b), KEY+str(expected)]:
        raise AssertionError((a, b, i, k, j, values))
    if full:
        _, hit = first(x, "00", DUE, name, site=2, vertical=True, flips=changes)
        if hit != (DUE if expected else None):
            raise AssertionError((a, b, i, k, j, hit))
    return name, expected


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print("A, relay and B", READS, "receiver", (DATE, PORT), "due", DUE, flush=True)
    for a, b in BITS:
        print(a, b, "source", source(a, b), "heads", replay(a, b, args.backend)[0], flush=True)
        for i, k, j in EDITS:
            name, out = check(a, b, i, k, j, args.backend, args.full)
            if out != stationary(a, b, i, k, j):
                raise AssertionError("native and half-line replays disagree")
            print(name, a, b, "edits", i, k, j, "result", out, flush=True)
