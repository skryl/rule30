"""A phase-independent four-read alarm on the ordinary Crossbar orbit."""

from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.track_chime.crossbar.track_chime_crossbar import install, marker


def alarms(trace):
    """Yield completion ticks. Each row lists sites -2, -1, 0 from left to right."""
    for t in range(11, len(trace)):
        if trace[t][1:] != trace[t-11][:2]:
            yield t


def window(r, cut):
    """Guaranteed positive window, in absolute ticks, with first reads at or after cut."""
    if cut < 0:
        raise ValueError("expected a nonnegative start")
    j = marker(r)-12
    k = max((j-3+18)//19, (cut-142+64)//65)
    start = 142+65*k
    return start, start+3-j+19*k+11


def replay(m, r, a, b, cut=0, *, force=None, backend="auto"):
    """Report the first completion after arming, or None through the bound on a miss."""
    if force not in (None, 0, 1):
        raise ValueError("expected an optional direction bit")
    start, stop = window(r, cut)
    gate = a and b
    selected = gate if force is None else force
    flip = (11, marker(r)+27) if gate != selected else None
    engine, rows = sample(install(m, r, a, b),
                          [(t, -2, 3) for t in range(cut, stop+1)], backend, flip=flip)
    hits = [cut+t for t in alarms(rows)]
    if any(t < marker(r) for t in hits):
        raise AssertionError("report outside the causal cone")
    if selected:
        if not any(t >= start+11 for t in hits):
            raise AssertionError("missed the certified window")
    elif hits:
        raise AssertionError("report on eastbound branch")
    return engine, hits[0] if hits else None


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--start", type=int, default=0)
    args = parser.parse_args()
    print("first read and final deadline", window(args.distance, args.start))
    for p, q in product((0, 1), repeat=2):
        print(p, q, "ordinary", replay(0, args.distance, p, q, args.start),
              "flipped", replay(0, args.distance, p, q, args.start, force=1-p*q))
