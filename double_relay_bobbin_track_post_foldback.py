"""Compute western inverse periods of Rule 30 by explicit pair tracing."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Tail:
    """Cells at sites 0, -1, -2, ... in that order."""

    prefix: str
    loop: str

    def __post_init__(self):
        if not self.loop or set(self.prefix + self.loop) - {"0", "1"}:
            raise ValueError("a binary tail needs a nonempty loop")

    def bit(self, j):
        if j < 0:
            raise ValueError("expected a nonnegative westward offset")
        n = len(self.prefix)
        return int(self.prefix[j] if j < n else self.loop[(j-n) % len(self.loop)])


def previous(output, pair):
    """The two input sites 0 and 1 specify the entire input at negative sites."""
    if pair not in range(4):
        raise ValueError("the eastern pair must fit two bits")
    center, right = divmod(pair, 2)
    trail, seen = [], {}
    n, p = len(output.prefix), len(output.loop)
    for j in range(n+4*p+1):
        if j >= n:
            key = (center, right, (j-n) % p)
            if key in seen:
                i = seen[key]
                prefix, loop = "".join(trail[:i]), "".join(trail[i:])
                period = (loop+loop).index(loop, 1)
                loop = loop[:period]
                while prefix and prefix[-1] == loop[-1]:
                    prefix = prefix[:-1]
                    loop = loop[-1]+loop[:-1]
                return Tail(prefix, loop)
            seen[key] = j
        trail.append(str(center))
        center, right = output.bit(j) ^ (center | right), center
    raise AssertionError("no cycle in four states per output phase")


def limit(output, ticks):
    """Return the proved upper cutoff and a multiple of every inverse period."""
    if ticks < 0:
        raise ValueError("negative duration")
    p = len(output.loop)
    if len(set(output.loop)) == 1 and p % 3:
        p *= 3
    q = p << ((ticks+1)//2)
    return len(output.prefix)+11*(q-p), q


def history(output, pairs):
    """Trace arbitrary eastern choices, checking all obtained periods."""
    rows = [output]
    for t, pair in enumerate(pairs, 1):
        row = previous(rows[-1], pair)
        a, q = limit(output, t)
        if q % len(row.loop) or len(row.prefix) > a:
            raise AssertionError((t, row, a, q))
        rows.append(row)
    return tuple(rows)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loop", nargs="?", default="0011")
    parser.add_argument("pairs", nargs="?", default="000")
    parser.add_argument("--prefix", default="")
    args = parser.parse_args()
    output = Tail(args.prefix, args.loop)
    for t, row in enumerate(history(output, map(int, args.pairs))):
        print(t, row, "period", len(row.loop), "divides", limit(output, t)[1])
