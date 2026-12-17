"""A common physical NOR of two generated moving heads.

The all-time claim is proved in Lean. The optional full scan covers each
prefix through the completion time of the first possible vertical 00.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.flare.pin.flare_pin import KEY, place
from research.flare.tidepool.flare_tidepool import DRIVE, install, prefix
from research.general.orbits.orbits import first, sample
from research.penta.needle.penta_needle import commands

PROGRAM = ("1", "0", "1", "0", "1", "1", "011")
PHASES = (94, 98, 57, 29)
DIST = (1, 3, 4, 6, 7, 9, 15)
DATE = 10546
PORT = place(DATE)
START = PORT + 8
READS = ((512, PORT + 528), (1280, PORT + 1294))
DUE = DATE + 2*PORT - 3
BITS = tuple(product(range(2), repeat=2))


def train(age):
    """Clip a moving single seed to its sixteen easternmost rays."""
    z = 1 << 15
    for _ in range(age):
        z ^= (z >> 1) | (z >> 2)
    return z


def payload(a, b):
    z = train(PHASES[2*a+b])
    return "101000"+f"{z:016b}"[::-1]


def source(a, b):
    """Independent source replay, finishing on exhaustion or an exact cycle."""
    w = f"{a}{1-a}{b}{1-b}"
    seen = {}
    k = 0
    while w:
        j = k % len(PROGRAM)
        if (j, w) in seen:
            return False, k, seen[j, w]
        seen[j, w] = k
        w = w[1:]+(PROGRAM[j] if w[0] == "1" else "")
        k += 1
        if k == 4 and w != f"{a}{b}":
            raise AssertionError((k, w))
    return True, k, None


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
        u = t if t < 640 or seen else t+640
        r = START+15-DIST[i]+u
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
    if heads[4:] != [(*READS[0], a), (*READS[1], b)]:
        raise AssertionError(heads)
    return heads, visits


def stationary(a, b, i, j):
    """Short independent replay on the driven half-line in source coordinates."""
    z = int(payload(a, b)[::-1], 2) << 2
    for t in range(DATE):
        if t == 512:
            z ^= i << 528
        if t == 1280:
            if (z >> 1294) & 1 != b:
                raise AssertionError("early edit changed the later head")
            z ^= j << 1294
        z = ((z << 1) | int(DRIVE[t % 11])) ^ (z | (z >> 1))
    return z & 1


def check(a, b, i, j, backend="auto", full=False):
    """Replay the installed row. Both edits are after that tick's observations."""
    x = board(a, b)
    changes = [r for r, flag in zip(READS, (i, j)) if flag]
    expected = int(not ((a ^ i) or (b ^ j)))
    name, (v, w, packet) = sample(x, [(*r, 1) for r in READS]+[(DATE, PORT-9, 10)],
                                  backend, flips=changes)
    if (int(v), int(w), packet) != (a, b, KEY+str(expected)):
        raise AssertionError((a, b, i, j, v, w, packet))
    if full:
        _, hit = first(x, "00", DUE, name, site=2, vertical=True, flips=changes)
        if hit != (DUE if expected else None):
            raise AssertionError((a, b, i, j, hit))
    return name, expected


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print("A and B", READS, "receiver", (DATE, PORT), "due", DUE, flush=True)
    for a, b in BITS:
        print(a, b, "source", source(a, b), "heads", replay(a, b, args.backend)[0], flush=True)
        for i, j in BITS:
            name, out = check(a, b, i, j, args.backend, args.full)
            if out != stationary(a, b, i, j):
                raise AssertionError("native and half-line replays disagree")
            print(name, a, b, "edits", i, j, "result", out, flush=True)
