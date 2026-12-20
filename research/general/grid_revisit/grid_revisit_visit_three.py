"""An independently writable three-bit register between fixed Rule 30 tails.

The 20-bit read trigger excludes the entire five-cell register. The same
five rays contain the incremented word five ticks later. Search the raw
trigger at every tick, then sample the input and output of each hit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row


PERIOD = 98304
MARK = f"{0xd6392:020b}"
EAST = f"{0x694d3:020b}"


def code(k):
    if k < 0:
        raise ValueError("negative register value")
    return sum(((k >> j) & 1) << (2*j) for j in range(3))


def compact(k):
    word = 0x1AC724E21 | (code(k) << 33)
    return Row(f"{word:038b}", -37, "0", EAST)


def read(bits):
    if len(bits) != 5 or bits[1::2] != "00":
        raise ValueError("expected three register cells separated by zeroes")
    return int(bits[::2], 2)


@dataclass(frozen=True)
class Step:
    tick: int
    operand: int
    output: int


def replay(k=5, through=2*PERIOD, *, write=None, backend="auto"):
    """Return every marked increment up through a trigger horizon.

    Optional write=(index,value) edits only the three result sites of
    one operation. All other input and output samples are endogenous.
    Output sampling extends five ticks beyond the final hit.
    """
    row = compact(k)
    engine, hits = rays(row, MARK, through, backend, site=-32)
    flips = []
    if write is not None:
        index, value = write
        if index < 0 or index+1 >= len(hits) or value not in range(8):
            raise ValueError("choose an output followed by another launch, and a three-bit value")
        t = hits[index]+5
        _, words = sample(row, [(t, t-37, 5)], backend)
        change = read(words[0]) ^ value
        flips = [(t, t-33-2*j) for j in range(3) if change >> j & 1]
    if not hits:
        return engine, ()
    queries = [(t, t-37, 5) for hit in hits for t in (hit, hit+5)]
    _, words = sample(row, queries, backend, flips=flips)
    return engine, tuple(Step(t, read(u), read(v))
                         for t, u, v in zip(hits, words[::2], words[1::2]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=5)
    parser.add_argument("--through", type=int, default=2*PERIOD)
    parser.add_argument("--write", nargs=2, type=int, metavar=("INDEX", "VALUE"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, steps = replay(args.start, args.through, write=args.write, backend=args.backend)
    print("runner", engine)
    for j, s in enumerate(steps):
        print(f"tick {s.tick:>8}   {s.operand:03b} -> {s.output:03b}")
        if args.write is not None and j == args.write[0]:
            print(f"    overwrite at {s.tick+5} with {args.write[1]:03b}")


if __name__ == "__main__":
    main()
