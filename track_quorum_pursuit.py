"""Replay false positives on periodic paths in the unshifted Queue header.

This checks all choices of sites for the first two or three positions of
a trial. The rest of the path never enters the calculation. Dates use
physical Queue ticks, starting each trial at 64 plus a multiple of the
period. The Lean proof checks the same trials by intersecting bit sets.
"""

from itertools import product

from track_quorum import rows


def survey(radius, length, max_period, limit=2112):
    """Map (period, sites) to first completion time for each binary word.

    The word is an integer with its earliest bit most significant. Each
    site tuple is allowed even when different choices at the same phase
    would be inconsistent for a path of period less than the word length.
    """
    if radius < 0 or length < 1 or max_period < 1 or limit < 0:
        raise ValueError("invalid band, word length, period or trial budget")
    band = list(rows(-radius, 2 * radius + 1, 64 + limit + length))
    results = {}
    for period in range(1, max_period + 1):
        for sites in product(range(-radius, radius + 1), repeat=length):
            first = {}
            for trial in range(limit // period):
                start = 64 + period * trial
                word = 0
                for j, site in enumerate(sites):
                    word = 2 * word + ((band[start + j] >> (site + radius)) & 1)
                first.setdefault(word, start + length - 1)
                if len(first) == 1 << length:
                    break
            results[period, sites] = first
    return results


def shield(period):
    """Calendar for avoiding 11 during the shared prefix at sites 0, 1."""
    if period < 1:
        raise ValueError("period must be positive")
    return [bits & 1 for bits in rows(0, 2, period)]


def main():
    print("radius length periods assignments covered last-first-completion")
    for radius, length, periods in [(4, 2, 32), (2, 3, 16)]:
        result = survey(radius, length, periods)
        hits = sum(len(first) for first in result.values())
        last = max(date for first in result.values() for date in first.values())
        print(radius, length, periods, len(result) * (1 << length), hits, last)


if __name__ == "__main__":
    main()
