"""Small moving-frame checks of the physical tap-spacing lemmas."""


def move(word, ticks):
    """An eastern suffix from a fixed moving column, low index first."""
    if min(word, ticks) < 0:
        raise ValueError("need nonnegative data and tick count")
    for _ in range(ticks):
        word ^= (word >> 1) | (word >> 2)
    return word


def changed(word, ticks):
    """Rightmost discrepancy with the seed, or -1 below the retained strip."""
    return (word ^ move(word, ticks)).bit_length()-1


def classification(word, ticks):
    """Does distance two contain the next or the next-but-one tap?"""
    j, k, m = (changed(word, ticks << order) for order in range(3))
    if j < 2:
        raise ValueError("the top discrepancy must have two retained neighbors")
    if k == j-2:
        return 2
    if k == j-1 and m == j-2:
        return 3
    return None


def partition(width, ticks):
    """Group all retained words by current top and common eastern material."""
    buckets = {}
    for word in range(1 << width):
        j = changed(word, ticks)
        if j >= 2:
            key = j, word >> (j+1)
            buckets.setdefault(key, set()).add(classification(word, ticks))
    return buckets
