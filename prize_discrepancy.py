"""Finite checks for the single-seed balance problem.

Tick t occupies bit t. The two simulations use opposite moving frames.
The path calculation uses only the OR inputs along each path. Its phase
correction comes from the two clocks proved in Rule30/PrizeDiscrepancy.lean.
All statistics are exact integers. No finite check establishes a limit.

    python3 prize_discrepancy.py 16384 --window 128
"""

import argparse
from dataclasses import dataclass
from math import isqrt


def center_bits(n: int) -> int:
    """Prefix on the infinite line, packed from the left edge like Counter.orbit."""
    if n < 0:
        raise ValueError("negative prefix length")
    row = 1
    bits = 0
    for t in range(n):
        bits |= row & (1 << t)
        row = (row << 2) ^ ((row << 1) | row)
    return bits


def path_bits(n: int) -> int:
    """Compute every path parity with bitwise operations on the right frame.

    For a path ending at tick t, the two OR inputs at row u have right
    indices t-1 and t-2. A path starting on tap r includes precisely the
    gates at (r+t)/2 <= u < t. The tap is 3 for odd t and 8 for even t.
    Set bits before the corresponding tap to zero.
    """
    if n < 0:
        raise ValueError("negative prefix length")
    mask = (1 << n) - 1
    even = ((1 << (n + n % 2)) - 1) // 3
    odd = mask ^ even
    row = 1
    parities = 0
    for u in range(n):
        gates = ((row << 1) | (row << 2)) & mask
        active = odd & ((1 << min(n, max(0, 2*u-2))) - 1)
        active |= even & ((1 << min(n, max(0, 2*u-7))) - 1)
        parities ^= gates & active & (-2 << u)
        row ^= gates
    return parities


def phase_bits(n: int) -> int:
    """From tick 20, the tap inputs are 00011011, repeated in time order."""
    if n < 0:
        raise ValueError("negative prefix length")
    blocks = max(0, (n-20+7)//8)
    phases = 0xd8 * (((1 << (8*blocks)) - 1) // 255)
    return (phases << 20) & ((1 << n) - 1)


def drift(parities: int, blocks: int) -> int:
    """Signed sum of the four parity changes per complete block."""
    if parities < 0 or blocks < 0:
        raise ValueError("negative parity word or block count")
    n = 20 + 8*blocks
    paths = parities & ((1 << n) - (1 << 20))
    return 2*(paths & phase_bits(n)).bit_count() - paths.bit_count()


def energy(bits: int, n: int, h: int) -> int:
    """Sum of squared h-window discrepancies, including zero-padded ends.

    Expand the squares by lag. A pair at distance j occurs h-j times.
    """
    if bits < 0 or bits.bit_length() > n or not 1 <= h <= n:
        raise ValueError("expected an n-bit prefix and 1 <= window <= n")
    total = h*n
    for j in range(1, h):
        mismatches = ((bits ^ (bits >> j)) & ((1 << (n-j)) - 1)).bit_count()
        total += 2 * (h-j) * (n-j - 2*mismatches)
    return total


@dataclass(frozen=True)
class Report:
    samples: int
    ones: int
    discrepancy: int
    complete_blocks: int
    signed_drift: int
    window: int
    energy: int
    discrepancy_bound: int


def verify(n: int, h: int) -> Report:
    """Cross-check the paths, the signed-drift formula and the window bound."""
    if not 1 <= h <= n:
        raise ValueError("expected 1 <= window <= samples")
    bits = center_bits(n)
    paths = path_bits(n)
    failures = (bits ^ paths ^ phase_bits(n)) >> 20
    if failures:
        t = 19 + (failures & -failures).bit_length()
        raise AssertionError(f"incorrect anchored bit at tick {t}")
    blocks = max(0, (n-20)//8)
    net = drift(paths, blocks)
    if n >= 20:
        m = 20 + 8*blocks
        if m - 2*(bits & ((1 << m) - 1)).bit_count() != -2 + 2*net:
            raise AssertionError("incorrect signed drift")
    e = energy(bits, n, h)
    bound = isqrt((n+h-1)*e) // h
    d = n - 2*bits.bit_count()
    if abs(d) > bound:
        raise AssertionError("discrepancy exceeds window bound")
    return Report(n, bits.bit_count(), d, blocks, net, h, e, bound)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("samples", type=int)
    parser.add_argument("--window", type=int, help="window length (default floor(sqrt(samples)))")
    args = parser.parse_args()
    h = args.window if args.window is not None else isqrt(max(0, args.samples))
    if not 1 <= h <= args.samples:
        parser.error("expected 1 <= window <= samples")
    report = verify(args.samples, h)
    for key, value in vars(report).items():
        print(f"{key}={value}")


if __name__ == "__main__":
    main()
