"""Finite checks of the capacity and temporal parity criteria."""

from math import gcd

from research.general.transitivity.transit import shift_register


def capacity(m, n):
    """Number of n-bit words avoiding m consecutive zeros."""
    if m < 0 or n < 0:
        raise ValueError("expected nonnegative widths")
    row = [0] + [1] * m
    for _ in range(n):
        row = [0] + [row[m] + row[r] for r in range(m)]
    return row[m]


def cycle_counts(order):
    """Yield representative, ordinary length, strided length, zero parities."""
    if not 3 <= order <= 24:
        raise ValueError("use a register order between 3 and 24")
    seen = bytearray(1 << order)
    for seed in range(1 << order):
        if seen[seed]:
            continue
        state, period = seed, 0
        zero_parity = [0] * order
        while not seen[state]:
            seen[state] = 1
            zero_parity[period % order] ^= 1 ^ (state & 1)
            state = shift_register(state, order)
            period += 1
        assert state == seed
        g = gcd(order, period)
        # A strided column visits exactly one residue class modulo g.
        parities = tuple(sum(zero_parity[j::g]) % 2 for j in range(g))
        yield seed, period, period // g, parities


def report(order):
    counts = list(cycle_counts(order))
    assert sum(p for _, p, _, _ in counts) == 1 << order
    good = sum(p for _, p, _, h in counts if all(h))
    longest = max(t for _, _, t, _ in counts)
    return len(counts), longest, good


if __name__ == "__main__":
    print("order  cycles  longest stride cycle  good seeds")
    for k in range(3, 20):
        ordinary, longest, good = report(k)
        print(f"{k:5}  {ordinary:6}  {longest:20}  {good:10}")
