"""One stationary read schedule for all tapes of a given width.

The compact replay checks the entire retained Queue strip for one full
period, including reads of the header between strobes. The Lean results
handle the stationary return rail and the infinite-time conclusions.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import count, product

from research.compass_queue.overview.compass_queue import Board, Observer, Program, check, evolve, header, launch, period
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


GROW = Program(("011",))
PANEL = Board(0, header(GROW))


def words(m):
    return tuple("".join(w) for w in product("01", repeat=m))


def masks(size):
    """The low mask bit varies first, as in Mask.masks."""
    return (w[::-1] for w in words(size))


def weight(radix, word):
    n = 0
    for bit in reversed(binary(word)):
        n = n*radix+int(bit)
    return n


def tape(word, mask):
    block = binary(word) or "0"
    return "".join(block if b == "1" else "0"*len(block) for b in binary(mask))


def steps(m):
    return tuple(2*weight(8, w) for w in words(m))


@dataclass(frozen=True)
class Strip:
    k: int
    ray: int
    clocks: tuple

    def at(self, strobe):
        return self.clocks[strobe % len(self.clocks)] & 1

    def replay(self, backend):
        """Check a period of the bare strip by full light-cone evolution."""
        requests = []
        width = len(PANEL.header)-self.ray
        for i, x in enumerate(self.clocks+(self.clocks[0],)):
            t = PANEL.P*i+1
            requests.append(((t, t+self.ray, width), x))
            if i < len(self.clocks):
                delta = 2*period(len(PANEL.data))-1
                requests.append(((t+delta, t+delta+self.ray, width), evolve(x, delta)))
        name, raw = sample(Row(PANEL.header), (w for w, _ in requests), backend)
        for (window, expected), data in zip(requests, raw, strict=True):
            if int(data[::-1], 2) != expected:
                raise AssertionError(("strip mismatch", window))
        return name, len(requests), requests[-1][0][0]


@lru_cache(maxsize=32)
def strip(k):
    ray = -PANEL.distance(k)
    start = evolve(int(PANEL.header[::-1], 2) << -ray, 1)
    x = start
    clocks = []
    for _ in range(2 << k):
        clocks.append(x)
        x = evolve(x, PANEL.P)
    if x != start:
        raise AssertionError("rectangle failed to close")
    h = 1 << k
    if any((x ^ y) != 1 for x, y in zip(clocks[:h], clocks[h:], strict=True)):
        raise AssertionError("half-period failed to complement exactly one bit")
    return Strip(k, ray, tuple(clocks))


class StripObserver(Observer):
    """Use the original Queue event parser, confined to the preserved strip."""

    def __init__(self, clock, word):
        self.clock = clock
        self.base = launch(0, word)
        self.tick = 0
        self.size = 1
        self.length = len(PANEL.data)

    def window(self, t, start, stop):
        if start < self.clock.ray or stop > len(PANEL.header):
            raise AssertionError(("read outside strip", start, stop))
        s, rest = divmod(t, PANEL.P)
        if rest not in (0, 2*period(self.length)-1):
            raise AssertionError(("unverified time", rest))
        x = self.clock.clocks[(s+self.base) % len(self.clock.clocks)]
        if rest:
            x = evolve(x, rest)
        width = stop-start
        n = x >> (start-self.clock.ray) & ((1 << width)-1)
        return f"{n:0{width}b}"[::-1]


@dataclass(frozen=True)
class Run:
    base: int
    commands: int
    terminal: int
    reread: int | None
    captured: int


def verify(clock, word, r, date):
    """Read all command witnesses through the generated zero or the end."""
    j = 3*(len(word)+3*r)
    if clock.k != j+2 or date < (112 << clock.k):
        raise ValueError("wrong depth or premature date")
    obs = StripObserver(clock, word)
    events = []
    growth = 0
    while growth <= r:
        event = obs.observe()
        events.append(event)
        if event.halted:
            break
        growth += event.head.bit == "1"
    check(GROW, word, events)
    reread = None
    if event.halted:
        if "1" in word or event.head.address != 3*len(word):
            raise AssertionError(("early end", word))
        terminal = event.head.end
    else:
        old = event.search[-1]
        terminal = old.end
        if (old.address, old.bit) != (j, None) or terminal != PANEL.P*((1 << clock.k)-obs.base):
            raise AssertionError(("wrong old terminal", old))
        scan = event.end
        while True:
            visit = obs.pop(PANEL, scan)
            if visit.bit is None or visit.address > j:
                raise AssertionError(("missed new zero", visit))
            scan = visit.end
            if visit.address == j:
                break
        reread = scan
        if visit.bit != "0" or scan != PANEL.P*((110 << clock.k)-obs.base):
            raise AssertionError(("wrong new zero", visit))
        if obs.ray(PANEL, scan, clock.k) != "0":
            raise AssertionError("the zero test did not clear the tap")
    z = obs.ray(PANEL, date*PANEL.P, clock.k)
    return Run(obs.base, len(events), terminal, reread, int(z))


@dataclass(frozen=True)
class Plan:
    m: int
    r: int
    mask: str
    date: int
    clock: Strip

    def direct(self, backend):
        """Replay the unshortened bare-strip trajectory through the last capture.

        Every input is a time shift of this single seed on the retained rays.
        No periodicity shortcut is used by the independent native runner.
        """
        last = self.date+max(launch(0, tape(w, self.mask)) for w in words(self.m))
        width = len(PANEL.header)-self.clock.ray
        requests = [(t, t+self.clock.ray, width) for i in range(last+1)
                    for t in (PANEL.P*i+1,)]
        name, raw = sample(Row(PANEL.header), requests, backend)
        for i, bits in enumerate(raw):
            if int(bits[::-1], 2) != self.clock.clocks[i % len(self.clock.clocks)]:
                raise AssertionError(("direct mismatch", i))
        return name, len(requests), requests[-1][0]

    def inspect(self, word):
        if len(word) != self.m:
            raise ValueError("unexpected width")
        result = verify(self.clock, tape(word, self.mask), self.r, self.date)
        if result.captured != int("1" not in word):
            raise AssertionError(("incorrect stationary input", word, result))
        return result


def plan(m, r=0, wait=0):
    """The mask search uses only the width, prior growth count and extra wait."""
    if min(m, r, wait) < 0:
        raise ValueError("negative field")
    n = max(1, m)
    shifts = steps(n)
    for h in count(1):
        clock = strip(3*(n*h+3*r)+2)
        start = (112 << clock.k)+wait
        zero = start+launch(0, "0"*(n*h))
        for mask in masks(h):
            d = weight(8**n, mask)
            if d == 0:
                continue
            for a in range(len(clock.clocks)):
                if clock.at(zero+a) and all(not clock.at(zero+a+i*d) for i in shifts if i):
                    return Plan(m, r, mask, start+a, clock)


def degree(m, r=0, wait=0, suffix=""):
    """Return a full-degree table for unchanged literals and a fixed suffix."""
    if min(m, r, wait) < 0:
        raise ValueError("negative field")
    clock = strip(3*(m+len(binary(suffix))+3*r)+2)
    start = (112 << clock.k)+wait
    offsets = tuple(launch(0, w+suffix) for w in words(m))
    order = sum(2 << (3*i) for i in range(m))
    for a in range((1 << clock.k)-order+1):
        table = tuple(clock.at(start+a+j) for j in offsets)
        if sum(table) % 2:
            return clock, start+a, table
    raise AssertionError("no odd table in the proved interval")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("--growth", type=int, default=0)
    parser.add_argument("--wait", type=int, default=0)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--direct", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    x = plan(args.width, args.growth, args.wait)
    print(f"mask {x.mask} tap {x.clock.k} ray {x.clock.ray} capture tick {PANEL.P*x.date}")
    for word in words(args.width):
        print(word or "empty", x.inspect(word))
    if args.replay:
        backend, windows, tick = x.clock.replay(args.backend)
        print(f"{backend} verified {windows} windows of the periodic strip through tick {tick}")
    if args.direct:
        backend, windows, tick = x.direct(args.backend)
        print(f"{backend} verified {windows} unshortened strobes through tick {tick}")
