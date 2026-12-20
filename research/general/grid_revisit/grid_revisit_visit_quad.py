"""Check the four data bits and their autonomous two-operation multiplexer."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit import grid_revisit_visit_pair as pair
from research.general.grid_revisit import grid_revisit_visit_three as reg
from research.general.orbits.orbits import rays, sample


def act(k, b, c, d, e):
    """Compute the expected B, C, D, E after one complete interval."""
    u, v = pair.act(k, b, c)
    if d not in (0, 1) or e not in (0, 1):
        raise ValueError("expected binary D and E")
    td = (1-c, 1, c, int(b == c), int(b == c), c, b ^ c, 1)[k]
    te = (1-c, (1-d) | b, d ^ (b & c), int(b == d), b ^ c,
          (b & (1-c)) if d else 1-(b & c), int((b & c) == d), 0)[k]
    return u, v, d ^ td, e ^ te


def install(k, b, c, d, e, suffix=""):
    act(k, b, c, d, e)
    return pair.attach(k, b, c, f"{int(d)}{int(e)}"+suffix)


@dataclass(frozen=True)
class Event:
    tick: int
    k: int
    data: tuple[int, int, int, int]


def replay(k=1, b=1, c=0, d=1, e=0, through=2*reg.PERIOD, *,
           suffix="", flip_d=None, backend="auto"):
    """Look for the raw marker. A diagnostic D flip acts just after the indexed hit."""
    row = install(k, b, c, d, e, suffix)
    engine, hits = rays(row, reg.MARK, through, backend, site=-32)
    flips = []
    if flip_d is not None:
        if flip_d not in range(len(hits)-1):
            raise ValueError("choose a hit with a later hit")
        t = hits[flip_d]
        flips = [(t, t-40)]
    _, words = sample(row, [(t, t-41, 9) for t in hits], backend, flips=flips)
    return engine, tuple(Event(t, reg.read(w[4:]), tuple(map(int, w[3::-1])))
                         for t, w in zip(hits, words))


def certificate():
    """Reconstruct QuadLane's compressed inputs from the physical row.

    All 64 initial assignments with E low travel simultaneously in 44-bit
    lanes. This replay uses the moving-frame trits from the 20-bit east.
    The last D and E are independent of the farther west. Changing only
    the initial E complements every later E and leaves all lower rays equal.
    """
    starts = [int(install(g+4*(p%2), (p>>1)&1, (p>>2)&1, (p>>3)&1, 0).data, 2)
              for p in range(16) for g in range(4)]
    y = sum(x << (44*i+2) for i, x in enumerate(starts))
    ones = (2**(44*64)-1)//(2**44-1)
    mask = ones*((2**42-1) << 2)
    clock = visit.Q[8:]+visit.Q[:8]
    drive = [ones*((1 << int(t))-1)*4 for t in clock]*64
    pages = [0]*16
    for n in range(128):
        for i in range(64):
            lane = (y >> (44*i)) & (2**44-1)
            pages[i//4] |= lane << (44*(128*(i%4)+n))
        for edge in drive:
            y = (y ^ ((y << 1) | (y << 2) | edge)) & mask
    changes = []
    for page in pages:
        z = page ^ pages[0]
        value = 0
        for i in range(512):
            lane = (z >> (44*i)) & (2**44-1)
            if lane % (2**39):
                raise ValueError("nonlocal page difference")
            value |= (lane >> 39) << (5*i)
        changes.append(value)
    return pages[0], changes


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--data", default="1010", metavar="BCDE")
    parser.add_argument("--through", type=int, default=2*reg.PERIOD)
    parser.add_argument("--flip-d", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(args.data) != 4 or set(args.data) - {"0", "1"}:
        parser.error("supply four bits in the order BCDE")
    engine, events = replay(args.start, *map(int, args.data), args.through,
                            flip_d=args.flip_d, backend=args.backend)
    print("runner", engine)
    for i, event in enumerate(events):
        print(f"tick {event.tick:>8}   K {event.k:03b}   B C D E", *event.data)
        if i == args.flip_d:
            print(f"    invert D after sampling at site {event.tick-40}")


if __name__ == "__main__":
    main()
