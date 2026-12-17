"""Compile a stationary readout and compare generated pairs with a supplied target.

The replay uses just the detector cone and the five-cell source, which
keeps a direct execution manageable. The entire left half-line can be
reconstructed from the same recipe by requesting more receiver cells.
"""
import argparse
from dataclasses import dataclass

from research.general.packets.relay import evolve, packed
from research.general.trit_latch.trit_latch import TRIT, PATTERN, left, previous

MASK = 0x77A33874


def rewind(source, ticks, rail):
    """Pull a prescribed left receiver back beside the free-running source.

    Cells of rail are ordered nearest first. No sample at or after ticks
    enters the compiler.
    """
    trace = []
    for _ in range(ticks):
        trace.append(source & 3)
        source = evolve(source, 1)
    n = len(rail)
    y = packed(rail).to_bytes((n+7)//8, "little")
    for pair in reversed(trace):
        y = previous(y, pair)
    return format(int.from_bytes(y, "little"), f"0{8*len(y)}b")[::-1][:n]


@dataclass(frozen=True)
class Station:
    ticks: int
    target: int = 1

    @property
    def packets(self):
        return 4*(self.ticks+15)+4+self.target

    @property
    def origin(self):
        return 22+110*self.packets-self.ticks

    @property
    def first(self):
        return self.ticks+15+216*self.packets+21

    @property
    def extent(self):
        """Number of cells left of the source through the fixed periodic tail."""
        return (36+326*self.packets+3320+143*(216*self.packets+15+self.ticks))

    def assemble(self, source, leftmost):
        width = self.origin-leftmost
        n = width-36-326*self.packets
        if n <= 0:
            raise ValueError("choose a larger detector cone")
        belt = TRIT.packet("swap01")[::-1]*self.packets + left(216*self.packets, n)[:n]
        ready = f"{MASK:036b}" + rewind(MASK, 15, belt)
        rail = rewind(source, self.ticks, ready)
        assert len(rail) == width
        return packed(rail[::-1]) | source << width

    def replay(self, source, periods=2):
        """Inspect the eight fixed cells on every tick, before and after capture.

        A second independent continuation flips the single exposed cell
        at capture. No other cell is changed in that continuation.
        """
        last = self.first + 17*periods
        leftmost = -last-6
        width = self.origin-leftmost
        x = self.assemble(source, leftmost)
        pulse = packed(PATTERN)
        seen = ([], [])
        y = None
        for t in range(last+1):
            assert x >> width == source
            if t == self.ticks:
                receiver = x >> (width-36) & ((1 << 36)-1)
                assert receiver == MASK
                y = x ^ (1 << width)
                accept = (source & 1) == self.target
            if (x >> (last-t)) & 255 == pulse:
                seen[0].append(t)
            x ^= (x >> 1) | (x >> 2)
            source = evolve(source, 1)
            if y is not None:
                if (y >> (last-t)) & 255 == pulse:
                    seen[1].append(t)
                y ^= (y >> 1) | (y >> 2)
        scheduled = list(range(self.first, last+1, 17))
        assert seen[0] == (scheduled if accept else [])
        assert seen[1] == ([] if accept else scheduled)
        return seen


def source_at(tick):
    return evolve(16, tick % 8)


def pair(x):
    return (x >> 3) & 1, (x >> 1) & 1


@dataclass(frozen=True)
class Query:
    target: tuple
    offset: int
    count: int
    loops: int = 0

    def __post_init__(self):
        if self.target not in ((0, 0), (0, 1), (1, 0), (1, 1)):
            raise ValueError("target must be two bits")
        if min(self.offset, self.count, self.loops) < 0 or self.count > 4:
            raise ValueError("use nonnegative inputs and at most four candidates")

    @property
    def lag(self):
        # The register holds exactly on 00. Align this comparison with
        # the requested pair by a cyclic offset independent of the input.
        r, = [k for k in range(4) if pair(source_at(k)) == self.target]
        return (-r) % 4

    @property
    def start(self):
        # Flipping the register at entry leaves all candidates unchanged.
        # Offset four does exactly that, setting the comparison polarity.
        d = source_at(self.offset+self.lag) & 1
        return self.offset + (4 if d != self.count % 2 else 0)

    @property
    def cutoff(self):
        return self.lag+self.count+8*self.loops

    def generate(self, size):
        x = source_at(self.start)
        for m in range(size):
            witness = pair(x)
            before = evolve(x, self.lag)
            after = evolve(before, 1)
            same = not ((before ^ after) & 1)
            assert witness == pair(source_at(self.offset+m))
            assert same == (witness == self.target)
            yield witness, before & 1, after & 1
            x = evolve(x, 1)

    def replay(self, periods=2):
        candidates = list(self.generate(self.count))
        hits = [j for j, (w, _, _) in enumerate(candidates) if w == self.target]
        assert len(hits) <= 1
        station = Station(self.cutoff)
        detected, changed = station.replay(source_at(self.start), periods)
        assert bool(detected) == bool(hits)
        return candidates, detected, changed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("target", choices=["00", "01", "10", "11"])
    p.add_argument("--offset", type=int, default=0)
    p.add_argument("--count", type=int, default=2)
    p.add_argument("--loops", type=int, default=0)
    p.add_argument("--periods", type=int, default=2)
    args = p.parse_args()
    if args.periods < 0:
        p.error("periods must be nonnegative")
    try:
        q = Query(tuple(map(int, args.target)), args.offset, args.count, args.loops)
    except ValueError as exc:
        p.error(str(exc))
    candidates, detected, changed = q.replay(args.periods)
    print(f"target {args.target}, lag {q.lag}, capture tick {q.cutoff}")
    for i, ((a, b), lo, hi) in enumerate(candidates):
        print(f" tick {i} generates {a}{b}, register at tick {i+q.lag} changes {lo} -> {hi}")
    print(f"sites -6 through 1 show {PATTERN} on ticks {detected}")
    print(f"after a one-cell diagnostic on a copy, ticks {changed}")


if __name__ == "__main__":
    main()
