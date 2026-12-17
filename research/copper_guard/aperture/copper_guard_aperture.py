"""Independent prefix projection and ordinary replay for the Reed aperture."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.copper_guard.reed.copper_guard_reed import LEFT, replay
from research.general.rule30.rule30 import Row

DATA = 0x47A495BF345D96522F9CECAF743B2408


def patch(n=0, right="0"):
    """Thirteen literal misses followed by fifteen other visits before acceptance."""
    if n < 0:
        raise ValueError("expected a nonnegative shift count")
    return Row(f"{DATA:0316b}"[::-1], 81 + 143*n, LEFT, right)


def blocked(visits=14, width=38):
    """Find an empty projection using exact sets and either eastern bit per tick.

    None inside the chart imposes no constraint on this tick. Dropping large
    sets can mask a contradiction, so returning None proves nothing.
    """
    if visits < 1 or width < 1:
        raise ValueError("expected positive visit and width counts")
    ticks = 11*(visits - 1)
    left = [int(bit(118 + 39*t)) for t in range(ticks)]
    rows = [{0} for _ in range(ticks + 1)]
    for n in range(1, width + 1):
        high = 1 << (n - 1)
        mask = 2*high - 1
        for t, words in enumerate(rows):
            if words is not None:
                more = words | {x + high for x in words}
                if t % 11 == 0:
                    more = {x for x in more if x & 255 == 8 & mask}
                rows[t] = more

        def advance(t, x):
            # The right neighbour can affect the high bit only if it is low.
            y = ((2*x + left[t]) ^ (x | (x >> 1))) & mask
            return (y,) if x & high else (y, y ^ high)

        for t in range(ticks):
            if rows[t] is not None and rows[t + 1] is not None:
                rows[t + 1] &= {y for x in rows[t] for y in advance(t, x)}
        for t in reversed(range(ticks)):
            if rows[t] is not None and rows[t + 1] is not None:
                rows[t] = {x for x in rows[t]
                           if any(y in rows[t + 1] for y in advance(t, x))}
        if any(words == set() for words in rows):
            return n
        rows = [words if words is not None and len(words) <= 56 else None
                for words in rows]
    return None


if __name__ == "__main__":
    print("First contradiction at width", blocked())
    print(replay(patch(), 480))
