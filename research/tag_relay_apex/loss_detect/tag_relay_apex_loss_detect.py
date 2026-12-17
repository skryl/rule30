"""One stationary two-pattern receiver for intact and damaged Apex flags."""

from argparse import ArgumentParser
from functools import lru_cache

from research.tag_relay_apex.beat.tag_relay_apex_beat import MARK, START, baseline

DAMAGED = "0011001"
TRANSIENT = 0xbfa00ffa385873175e9027ec


def missed(t):
    """Sensor samples during and after the specific one-cell loss."""
    if 2066 <= t < 2162:
        return (TRANSIENT >> (t-2066)) & 1
    return baseline(t)


@lru_cache(maxsize=16)
def probes(m):
    """The healthy and damaged windows finish with the same high probes."""
    if m < 0:
        raise ValueError("negative probe count")
    return tuple(next(j for j in range(b, b+7) if baseline(START+j))
                 for b in range(417, 417+395*m, 395))


@lru_cache(maxsize=16)
def pattern(m, hit):
    if m < 0:
        raise ValueError("negative probe count")
    length = 395*m+29
    if hit:
        return "".join(str(missed(START-5+j)) for j in range(length+5))
    return MARK+"".join(str(baseline(START+j)) for j in range(len(MARK), length))


def test(column, m, hit, *, dense=False):
    """Slide one pattern at every time with enough later samples."""
    offset = 5 if hit else 0
    points = probes(m)
    length = offset+395*m+29
    prefix = pattern(m, hit) if dense else (DAMAGED if hit else MARK)
    hits = []
    t = column.find(prefix)
    while t >= 0 and t+length <= len(column):
        if dense or all(column[t+offset+j] == "1" for j in points):
            hits.append(t)
        t = column.find(prefix, t+1)
    return tuple(hits)


def detect(column, m, *, dense=False):
    """Common report starts, five ticks before each healthy prefix."""
    hits = set(test(column, m, True, dense=dense))
    hits.update(t-5 for t in test(column, m, False, dense=dense) if t >= 5)
    return tuple(sorted(hits))


if __name__ == "__main__":
    from research.tag_relay_apex.siren_retry.tag_relay_apex_siren_retry import replay

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", choices=("1", "10", "0", ""), nargs="?", default="1")
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--faults", nargs="*", type=int, default=[])
    args = parser.parse_args()
    result = replay(args.seed, args.steps, args.faults)
    print("Original intact packet starts", result.hits)
    print("Damaged packet starts", test(result.column, 8, True))
    for dense in (False, True):
        print("Dense" if dense else "Sparse", "combined starts",
              detect(result.column, 8, dense=dense))
