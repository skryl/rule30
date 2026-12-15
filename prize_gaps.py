"""Right-neighbor restrictions under an alternating Rule 30 boundary.

Use `python3 prize_gaps.py` to reproduce the finite checks behind
Rule30/PrizeGaps.lean. A prefix of the right ray has a fresh, arbitrary
exterior bit each tick. Passing this search only establishes compatibility
with that finite model. Lean checks the exclusions independently.
"""

from collections.abc import Iterator
from functools import lru_cache

from center_certificate import Prefixes


class GapMasks(Prefixes):
    """Bit u records membership of the width-bit right prefix u."""

    def __init__(self, width: int):
        if width < 1:
            raise ValueError("width must be positive")
        super().__init__(width)
        self.low = self.full // 3
        self.high = self.low << 1

    def back(self, target: int) -> int:
        """Both exterior choices at both ticks must lead to target."""
        return self.pre(0, self.pre(1, target))

    def wait(self, target: int, pairs: int) -> int:
        """Allow an unobserved sequence of low/high pairs."""
        for _ in range(pairs):
            target = self.back(target)
        return target

    @lru_cache(maxsize=4096)
    def read(self, bit: str, target: int) -> int:
        """A mismatch rejects the sample. A match requires the continuation."""
        if bit not in ("0", "1"):
            raise ValueError("expected a binary sample")
        return (self.low if bit == "1" else self.high) | self.back(target)

    def gap(self, distance: int, target: int) -> int:
        """Read 1 and distance-1 zeros. The next 1 is checked by target."""
        if distance < 1:
            raise ValueError("gap must be positive")
        for _ in range(distance - 1):
            target = self.read("0", target)
        return self.read("1", target)

    def avoid(self, *distances: int) -> int:
        """Prefixes from which no branch has exactly the specified gaps."""
        target = self.low  # mismatch on the terminal high sample
        for distance in reversed(distances):
            target = self.gap(distance, target)
        return target

    def invariant(self, safe: int) -> tuple[int, int]:
        """Largest subset of safe closed under every pair transition."""
        current = safe
        depth = 0
        while (new := safe & self.back(current)) != current:
            current = new
            depth += 1
        return current, depth


@lru_cache(maxsize=8)
def _masks(width: int) -> GapMasks:
    return GapMasks(width)


def accepts_response(word: str, width: int = 7) -> bool:
    """Whether some width-bit prefix and exterior choices give this word."""
    table = _masks(width)
    rejected = 0
    for bit in reversed(word):
        rejected = table.read(bit, rejected)
    return rejected != table.full


def response_prefixes(length: int, width: int = 7) -> Iterator[str]:
    """Enumerate feasible responses in temporal order, sampling on low ticks.

    Reject suffixes that have no possible starting state, then prepend
    observations. Each accepted word is yielded once, in colexicographic order.
    """
    if length < 0:
        raise ValueError("length must be nonnegative")
    table = _masks(width)
    stack = [("", 0)]
    while stack:
        suffix, rejected = stack.pop()
        if len(suffix) == length:
            yield suffix
            continue
        for bit in ("1", "0"):
            start = table.read(bit, rejected)
            if start != table.full:
                stack.append((bit + suffix, start))


def local_four(table: GapMasks) -> int:
    """Require the correct neighbors of a gap of four at this pair."""
    local = table.full
    for gaps in ((4, 2), (4, 3), (4, 4), (5, 4), (3, 4)):
        local &= table.avoid(*gaps)
    return local


def four_invariant(table: GapMasks) -> tuple[int, int]:
    """Guarantee 2→4→5 around each four, now and at all later pairs."""
    return table.invariant(local_four(table))


# At distance eleven, the near and far models share these observations.
# "H" means high with its right neighbor free. "0" and "1" mean low
# with the specified value on its immediate right.
OVERLAP = "0HHH1H00" "00011HHH" "0HHH1H00"


def overlap_possible(word: str) -> bool:
    """Use ten cells to the right of the new boundary at distance 11."""
    table = _masks(10)
    rejected = 0
    for symbol in reversed(word):
        if symbol == "H":
            rejected = table.pre(1, rejected)
        else:
            rejected = table.pre(0, rejected)
            rejected |= table.low if symbol == "1" else table.high
    return rejected != table.full


def projection(table: GapMasks, terminal: int) -> int:
    """Force a target after 24 ticks or the prescribed overlapping trace."""
    def sample(index: int, high: bool) -> int:
        low = table.full // ((1 << (1 << index)) + 1)
        return table.full ^ low if high else low

    lower = terminal
    upper = table.full
    for j in reversed(range(len(OVERLAP))):
        symbol = OVERLAP[j]
        label = sample(10, symbol == "H")
        if symbol != "H":
            label &= sample(11, symbol == "1")
        lower = table.pre(j % 2, lower)
        upper = lower | (label & table.pre(j % 2, upper))
    return upper


def four_guard(table: GapMasks) -> int:
    """Obtain the local four restriction at pair 50 via four possible starts."""
    goal = local_four(table)
    # The common terminal time of all four tests is pair 50.
    result = projection(table, table.wait(goal, 12))
    for delay, remaining in ((4, 16), (2, 18), (5, 23)):
        result = table.wait(result, delay) | projection(table, table.wait(goal, remaining))
    return table.wait(result, 15)



def main() -> None:
    wide = GapMasks(17)
    forbidden = wide.avoid(5, 4)
    for delay in (28, 29):
        count = wide.size - wide.wait(forbidden, delay).bit_count()
        print(f"Width 17, delays of {delay} pairs, [5, 4] has {count} starting prefixes.")

    table = GapMasks(13)
    print(f"Width 10, shared trace possible at +11: {overlap_possible(OVERLAP)}")
    print(f"Width 13, all prefixes meet the pair-50 guard: {four_guard(table) == table.full}")
    safe, depth = four_invariant(table)
    print(f"Width 13, {safe.bit_count()} safe prefixes after {depth} refinements.")
    for gap, delay in ((3, 1), (5, 14)):
        # The last high is an observation, then one pair leads into safe.
        entry = table.gap(gap, table.low | table.back(safe))
        count = table.size - table.wait(entry, delay).bit_count()
        print(f"Gap {gap} at pair {delay} has {count} possible entry violations.")


if __name__ == "__main__":
    main()
