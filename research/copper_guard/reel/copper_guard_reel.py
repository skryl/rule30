"""Two live inputs and a forced cancel on a single Reed receiver.

Replay at small physical ranks or prescribed gaps. A shortened installation
is used for numerical checks. Lean covers the unbounded Fuse family.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_queue.flare.compass_queue_flare import bit
from research.copper.dart.copper_dart import advance, ranks, walk
from research.copper.pad.copper_pad import predecessor
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WEST = "".join(bit(37-j) for j in range(143))
GUIDE = 33458732


@dataclass(frozen=True)
class Setup:
    row: Row
    left: int
    right: int
    station: int
    time: int
    contact: int

    @property
    def visit(self):
        return self.contact + 13

    @property
    def turn(self):
        return self.time + (self.right-self.left-1)//2

    @property
    def due(self):
        return self.visit+2*self.station-5


def install(gap, a, b, travel, tail="", setup=2):
    """Compute the target east, prepend a single plate, invert from visit."""
    if not 0 < gap <= 2*travel or setup < 0 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected bits, positive gap at most twice travel and nonnegative setup")
    h = (gap-1)//2
    visit = setup+travel+13
    # Compact station, preserving the formal phase and modulo-three residue.
    first = 32*visit+20
    station = first+(231+247*visit-first) % 429
    right = station+travel+14
    raw = str(1-b)+"0"*(gap-1)+str(a)+binary(tail)
    moving = walk(int(raw[::-1], 2), h)
    incoming = walk(moving << (2*travel+2-gap), travel-h)
    final = walk(GUIDE | (incoming << 25), 13)
    bits = [int(bit(126+i-station)) for i in range(visit, station-7)]
    bits += [8 >> i & 1 for i in range(7)]
    bits += [final >> j & 1 for j in range(final.bit_length())]
    for _ in range(visit):
        bits = predecessor(bits)
    row = Row("".join(map(str, bits)), 0, WEST)
    return Setup(row, right-gap, right, station, setup, setup+travel)


def listen(column):
    """Seven states. None is closed. The output is a one-tick pulse."""
    state = (0, "1")
    for t, value in enumerate(column):
        if state is None:
            return
        phase, last = state
        if last == value == "0":
            if phase != 2:
                yield t
            state = None
        else:
            state = ((phase+1) % 3, value)


def replay(gap, a, b, travel, tail="", setup=2, backend="auto", *, edit=None):
    """Verify both paths, all scheduled Wicket visits and the full first report."""
    q = install(gap, a, b, travel, tail, setup)
    turns = q.turn-setup
    flips = []
    u, v = edit if edit is not None else (a, b)
    if u != a:
        flips.append((q.turn, q.right-turns))
    if v != b:
        flips.append((q.turn, q.left+turns))
    first = (v, u, 0).index(0)
    end = q.due+44
    windows = [(i, 2, 1) for i in range(end+1)]
    windows += [(setup+t, q.left+t, gap-2*t+1) for t in range(turns+1)]
    windows += [(q.contact, q.station+12, 3)]
    for i in range(first+1):
        windows += [(q.visit+11*i, q.station-7, 8), (q.visit+11*i+8, q.station-7, 6)]
    windows.sort()
    mode, values = sample(q.row, windows, backend, flips=flips)
    data = dict(zip(windows, values))
    for t in range(turns+1):
        path = data[setup+t, q.left+t, gap-2*t+1]
        if path != str(1-b)+"0"*(gap-2*t-1)+str(a):
            raise AssertionError(("transport", t, path))
    card = data[q.contact, q.station+12, 3]
    if ("1" in card[:2]) != (not v) or v and int(card[2]) != u:
        raise AssertionError(("turn", card, u, v))
    for i in range(first+1):
        head = data[q.visit+11*i, q.station-7, 8]
        wicket = data[q.visit+11*i+8, q.station-7, 6]
        if head != "0001000"+str(int(i == first)) or int(wicket[3]) != (v, u, 0)[i]:
            raise AssertionError(("gate", i, head, wicket))
        if i == first and wicket != "011011":
            raise AssertionError(("release", wicket))
    column = "".join(data[i, 2, 1] for i in range(end+1))
    tick = q.due+11*first
    hits = tuple(listen(column))
    if column.find("00")+1 != tick or hits != (() if u and v else (tick,)):
        raise AssertionError(("listener", tick, column.find("00")+1, hits))
    return mode, tick, hits


def ranked(k, native=None, setup=2):
    """Replay actual small ranks at a common compressed transport delay."""
    tap, pair, tail = ranks(k, native)
    travel = (max(pair)+1)//2
    strips, expected = [], []
    for a, b in product((0, 1), repeat=2):
        q = install(pair[a], a, b, travel, tail, setup)
        j = q.right+len(tail)-setup-127
        strips.append(sum(q.row[j+i] << i for i in range(128)))
        expected.append((q.right-setup-j, q.left-setup-j))
    period = 128 << (k+1)
    one = advance(strips, period, native)
    two = advance(one, period, native)
    for x, y, z, target in zip(strips, one, two, expected):
        found = ((x ^ y).bit_length()-1, (x ^ z).bit_length()-1)
        if found != target:
            raise AssertionError(("ranks", found, target))
    return tap, pair, tail, travel


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--rank", type=int, default=5)
    parser.add_argument("--native")
    args = parser.parse_args()
    tap, pair, tail, travel = ranked(args.rank, args.native)
    print("rank", args.rank, "tap", tap, "gaps", pair, "travel", travel)
    for a, b in product((0, 1), repeat=2):
        print((a, b), replay(pair[a], a, b, travel, tail))
