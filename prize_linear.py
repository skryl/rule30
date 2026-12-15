"""Exact finite-prefix costs in two restricted models for the Rule 30 center.

Run python3 prize_linear.py 1024 --masks to reproduce the Lean certificates.
Both optima are for prefixes starting at tick zero. Neither measures the time
to compute one bit from a binary index.
"""

import argparse
from dataclasses import dataclass
import json

from prize_discrepancy import center_bits
from rule30 import binary


def center_word(n: int) -> str:
    """Center outputs in chronological order."""
    if n < 1:
        raise ValueError("expected a positive prefix length")
    return format(center_bits(n), f"0{n}b")[::-1]


def _mix(word: int, mask: int) -> int:
    """Output bit j is the parity of word[j+i] for set bits i in mask."""
    value = 0
    while mask:
        low = mask & -mask
        value ^= word >> (low.bit_length() - 1)
        mask ^= low
    return value


@dataclass(frozen=True)
class Recurrence:
    order: int
    taps: int
    witness: int

    def verify(self, bits: str) -> bool:
        """Check the recurrence and the obstruction to every smaller order."""
        n, d = len(binary(bits)), self.order
        if not n or not 0 <= d <= n or not 0 <= self.taps < (1 << d):
            return False
        x = int(bits[::-1], 2)
        # The recurrence must hold wherever its whole window is present.
        if ((_mix(x, self.taps) ^ (x >> d)) & ((1 << (n - d)) - 1)) != 0:
            return False
        if d == 0:
            return self.witness == 0
        # A shorter recurrence would also hold for this XOR of shifted
        # copies. It cannot produce a one after d-1 initial zeros.
        if self.witness <= 0 or self.witness.bit_length() + d - 1 > n:
            return False
        return _mix(x, self.witness) & ((1 << d) - 1) == 1 << (d - 1)


def recurrence(bits: str) -> Recurrence:
    """Search by Berlekamp–Massey. The verifier does not use this algorithm."""
    if not binary(bits):
        raise ValueError("expected a nonempty word")
    connection = previous = distance = 1
    order = past = 0
    witness, width = 0, 1
    for t, char in enumerate(bits):
        past = (past << 1) | int(char)
        if (past & connection).bit_count() & 1:
            old = connection
            connection ^= previous << distance
            if 2 * order <= t:
                # Before the last order jump, the old connection vanishes
                # from index 'order' up to t-1, then disagrees at t.
                witness, width = old, order + 1
                previous, distance = old, 0
                order = t + 1 - order
        distance += 1

    # Convert delay i to forward offset d-i, with explicit zero padding.
    taps = int(format(connection, f"0{order+1}b")[::-1], 2) ^ (1 << order)
    return Recurrence(order, taps, int(format(witness, f"0{width}b")[::-1], 2))


@dataclass(frozen=True)
class Generator:
    states: int
    return_to: int

    def verify(self, bits: str) -> bool:
        """Read bits[0:states] in order, then loop back to return_to."""
        n, m, i = len(binary(bits)), self.states, self.return_to
        if not 0 <= i < m <= n:
            return False
        # The suffix beginning at m-1 never appeared earlier. The generator
        # cannot have repeated a state yet, as its future would repeat too.
        if bits.find(bits[m - 1:]) != m - 1:
            return False
        # Copying the suffix of the state path also handles overlapping runs.
        return bits[m:] == bits[i:i + n - m]


def generator(bits: str) -> Generator:
    """Find the longest suffix that occurs strictly earlier, overlaps allowed."""
    n = len(binary(bits))
    if not n:
        raise ValueError("expected a nonempty word")
    lo, hi = 0, n
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if bits.find(bits[mid:], 0, n - 1) == -1:
            lo = mid
        else:
            hi = mid
    return Generator(hi, bits.find(bits[hi:], 0, n - 1))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, nargs="?", default=1024)
    parser.add_argument("--masks", action="store_true", help="include the two XOR masks in hex")
    args = parser.parse_args()
    if args.length < 1:
        parser.error("expected a positive prefix length")
    bits = center_word(args.length)
    linear, machine = recurrence(bits), generator(bits)
    if not linear.verify(bits) or not machine.verify(bits):
        raise RuntimeError("invalid certificate")
    result = {
        "length": len(bits),
        "linear_order": linear.order,
        "states": machine.states,
        "return_to": machine.return_to,
        "unique_suffix": bits[machine.states - 1:],
    }
    if args.masks:
        result.update(taps=hex(linear.taps), witness=hex(linear.witness))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
