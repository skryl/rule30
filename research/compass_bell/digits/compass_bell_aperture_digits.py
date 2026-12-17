"""A six-phase generated parity test and its stationary Rule 30 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch.far.watch_far import commands, load, pack
from research.watch.program.watch_program import STABLE, WALL
from research.watch.store.watch_store import left_cone

PROGRAM = Program(("", "010", "", "100", "010", "001"))
DATA = ("000000", "000100")
GAP = "000010"
END = "000001"
TEXT = bytes.maketrans(b"\0\1", b"01")


def tape(h, m, n, p, q):
    """Two blocks of six-bit packets. No original bit can mark."""
    if min(h, m, n) < 0 or p not in (0, 1) or q not in (0, 1):
        raise ValueError("expected nonnegative lengths and two bits")
    def side(u, b):
        return DATA[1] * ((2*u) << h) + DATA[b] * (1 << h)
    return side(m, p) + GAP + side(n, q) + END


def parts(h, word):
    """Count packets and read the last literal on each side."""
    if h < 0:
        raise ValueError("negative depth")
    binary(word)
    chunks = (word[i:i+6] for i in range(0, len(word), 6))

    def side(end):
        length, bit = 0, None
        for chunk in chunks:
            if chunk == end:
                break
            if chunk not in DATA:
                raise ValueError("malformed packet")
            bit = int(chunk[3])
            length += 1
        if not length:
            raise ValueError("missing data")
        return length >> (h+1), bit

    m, p = side(GAP)
    n, q = side(END)
    if tape(h, m, n, p, q) != word:
        raise ValueError("word outside the certified input family")
    return m, n, p, q


def margin(h, width):
    """Number of extra common pairs, independent of both operands."""
    return (4*(1 << h)-1)*width + 3*(1 << h) + h + 2 - width//2


def lengths(h, m, n, compact=False):
    c = 0 if compact else margin(h, m+n)
    return 2*(c+m), 2*(c+n)


def encode(h, word, *, compact=False):
    """Compile the complete fixed-tail row, without running the source."""
    m, n, p, q = parts(h, word)
    d, r = lengths(h, m, n, compact)
    width = 155*(3*r+15)
    west = left_cone(commands(r, ""), width)[::-1].translate(TEXT).decode()
    east = f"{pack(d+2, load(6, p, q)):b}"[::-1]
    return Row(west+east, 1-width, WALL.translate(TEXT).decode(), "0")


def source(word):
    """Execute individual commands and record regenerated queues."""
    waves = []
    boundary = len(word)
    for j, (phase, queue) in enumerate(PROGRAM.states(word, 5*len(word)+6)):
        if j == boundary:
            if phase != 0 or len(queue) % 3:
                raise AssertionError((phase, queue))
            units = [queue[i:i+3] for i in range(0, len(queue), 3)]
            a = units.index("010")
            b = len(units)-2-a
            if units != ["100"]*a + ["010"] + ["100"]*b + ["001"]:
                raise AssertionError(queue)
            waves.append((j, a, b))
            if len(waves) > 1 and waves[-2][1:] == (0, 0) == (a, b):
                return None, tuple(waves)
            boundary += len(queue)
        if phase == 2 and queue.startswith("1"):
            if not waves or j+1 != boundary:
                raise AssertionError((j, queue))
            return j, tuple(waves)
    raise AssertionError("expected a marked one or an exact recurrent state")


@dataclass(frozen=True)
class Trace:
    backend: str
    waves: tuple
    mark: int | None
    first: int | None
    through: int
    crossings: int
    flip: tuple | None
    changed: int | None


def replay(h, m, n, p, q, backend="auto", *, compact=False, change=None):
    """Sample the detector on every raw tick. A flip runs on a second copy."""
    word = tape(h, m, n, p, q)
    row = encode(h, word, compact=compact)
    d, r = lengths(h, m, n, compact)
    if change is not None and (d != r or not 0 <= change < d):
        raise ValueError("a diagnostic requires matching depths and a live crossing")
    j, waves = source(word)
    if waves[0][1:] != ((2*m+p) << h, (2*n+q) << h):
        raise AssertionError(waves)
    t = 30*max(d, r)+150
    output = 30*d+90
    events = [(k, 0, 3) for k in range(t+1)]
    events += [(0, 33+12*d, 2), (t, 1, 13)]
    if d == r:
        events += [(60+30*k, 4+12*(d-k), 1) for k in range(d)]
    events.sort()
    device, values = sample(row, events, backend)

    def inspect(values):
        detector = [w for w in values if len(w) == 3]
        first = next((k for k, w in enumerate(detector) if w[:2] == "01"), None)
        if first is None:
            terminal = next(w for w in values if len(w) == 13)
            if int(terminal[::-1], 2) not in STABLE:
                raise AssertionError(("no certified silent prefix", terminal))
        return first, detector[output][2]

    first, seen = inspect(values)
    if (first is None) != (j is None):
        raise AssertionError((first, j))
    ports = next(w for w in values if len(w) == 2)
    if ports != f"{p}{q}":
        raise AssertionError(ports)
    copies = [int(w) for w in values if len(w) == 1]
    if d == r:
        if int(seen) != p ^ q or copies != [p ^ q ^ (k % 2) for k in range(d)]:
            raise AssertionError((seen, copies))
        if first is not None and not compact and first != 70+10*j+1:
            raise AssertionError((first, j))
    elif first != 30*min(d, r)+60+int(r < d):
        raise AssertionError(first)
    if not compact and first is not None and first < 2*j:
        raise AssertionError((first, j))
    flip = changed = None
    if change is not None:
        flip = 60+30*change, 4+12*(d-change)
        _, trial = sample(row, events, backend, flip=flip)
        changed, altered = inspect(trial)
        if (changed is None) == (first is None) or altered == seen:
            raise AssertionError((first, changed, seen, altered))
    return Trace(device, waves, j, first, t, len(copies), flip, changed)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("pq", choices=["00", "01", "10", "11"])
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--change", type=int)
    args = parser.parse_args()
    print(replay(args.h, args.m, args.n, *map(int, args.pq), backend=args.backend,
                 compact=args.compact, change=args.change))
