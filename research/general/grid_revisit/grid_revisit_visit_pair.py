"""Run the three command cells and the two interacting data cells."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_visit_three as reg
from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row


def act(k, b, c):
    """Physical bits B, C in order of increasing ray index."""
    if k not in range(8) or b not in (0, 1) or c not in (0, 1):
        raise ValueError("expected a three-bit command and two data bits")
    return (b ^ int(k in (1, 3, 6)), c ^ int(k in (4, 5, 6)) ^ (b & int(k in (3, 7))))


def attach(k, b, c, suffix=""):
    """Suffix bits are rays 40, 41, ... starting nearest C."""
    act(k, b, c)
    if set(suffix) - {"0", "1"}:
        raise ValueError("expected a binary suffix")
    return Row(suffix[::-1]+f"{int(c)}{int(b)}"+reg.compact(k).data,
               -39-len(suffix), "0", reg.EAST)


@dataclass(frozen=True)
class Event:
    tick: int
    k: int
    b: int
    c: int
    next_k: int
    d: int
    next_d: int


def replay(k=6, b=1, c=1, through=2*reg.PERIOD, *, suffix="", flip_b=None, backend="auto"):
    """Find every trigger and sample the live cells at the hit, +1 and +5.

    Optional flip_b indexes a hit where just B is inverted after sampling.
    No data site can alter any trigger site because all lie farther west
    in the moving frame. The hit search can therefore be reused.
    """
    row = attach(k, b, c, suffix)
    engine, hits = rays(row, reg.MARK, through, backend, site=-32)
    flips = []
    if flip_b is not None:
        if flip_b not in range(len(hits)-1):
            raise ValueError("choose an event with a following trigger")
        t = hits[flip_b]
        flips = [(t, t-38)]
    windows = [q for t in hits for q in ((t, t-40, 8), (t+1, t+1-40, 1), (t+5, t+5-37, 5))]
    _, words = sample(row, windows, backend, flips=flips)
    events = tuple(Event(t, reg.read(a[3:]), int(a[2]), int(a[1]), reg.read(z), int(a[0]), int(d))
                   for t, a, d, z in zip(hits, words[::3], words[1::3], words[2::3]))
    return engine, events


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=6)
    parser.add_argument("--b", type=int, default=1)
    parser.add_argument("--c", type=int, default=1)
    parser.add_argument("--suffix", default="")
    parser.add_argument("--through", type=int, default=2*reg.PERIOD)
    parser.add_argument("--flip-b", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, events = replay(args.start, args.b, args.c, args.through, suffix=args.suffix,
                            flip_b=args.flip_b, backend=args.backend)
    print("runner", engine)
    for i, e in enumerate(events):
        print(f"tick {e.tick:>8}   K {e.k:03b}   C B {e.c} {e.b}   "
              f"D {e.d} -> {e.next_d} at +1   K {e.next_k:03b} at +5")
        if i == args.flip_b:
            print(f"    invert B after sampling at {e.tick-38}")


if __name__ == "__main__":
    main()
