"""Replay the travelling-wave certificate for moving-frame prefix visits."""

from math import gcd


def shift_register(word, order):
    """Shift one site. Low bit is v(i), high bit is v(i+order-1)."""
    if order < 3 or not 0 <= word < 1 << order:
        raise ValueError("expected a register of at least three bits")
    appended = (word ^ ((word >> 1) | (word >> 2))) & 1
    return (word >> 1) | (appended << (order - 1))


def cycle(order, start):
    states = [start]
    x = shift_register(start, order)
    while x != start:
        states.append(x)
        x = shift_register(x, order)
    return states


def visit_times(states, order, width):
    """Returns one time per word when the sampled orbit covers all words."""
    if not 0 < width <= order:
        raise ValueError("expected 1 <= width <= order")
    p = len(states)
    times = [-1] * (1 << width)
    for t in range(p // gcd(order, p)):
        j = states[order * t % p] & ((1 << width) - 1)
        if times[j] == -1:
            times[j] = t
    if min(times) < 0:
        raise ValueError("cycle does not cover this width")
    return times


def verify_nine():
    """Check the order-11 cycle and every tick of the clipped Rule 30 row."""
    order, width = 11, 9
    states = cycle(order, 1)
    period = len(states)
    assert period == 1839 and gcd(period, order) == 1
    times = visit_times(states, order, width)
    assert all(0 <= t < period for t in times)
    assert (836 * order) % period == 1
    drift = order * pow(2, width + 2 * period, period) % period
    assert drift == 4 and (states[0] ^ states[drift]) & 1

    length = 3685
    row = sum((states[i % period] & 1) << i for i in range(length))
    seen = set()
    for t in range(period):
        current = row & 511
        assert current == states[t * order % period] & 511
        if current not in seen:
            assert times[current] == t
            seen.add(current)
        row ^= (row >> 1) | (row >> 2)
    assert len(seen) == 512
    return period, len(seen), max(times)


if __name__ == "__main__":
    p, words, final = verify_nine()
    print(f"Period {p}. All {words} nine-bit words appeared by tick {final}.")
