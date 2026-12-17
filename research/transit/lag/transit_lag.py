"""Readouts and logical writes on one raw or mixed Rule 30 register."""

from collections.abc import Sequence
from functools import cache

from research.transit.instruction.transit_instruction import five, instruction, orbit, physical, shear


def combine(line: Sequence[int], mask: Sequence[int], start: int = 0) -> int:
    """XOR selected samples of a periodic binary line."""
    return sum(line[(start+k) % len(line)] & bit for k, bit in enumerate(mask)) & 1


def rotate(x: int, r: int, n: int) -> int:
    r %= n
    return x >> r | (x & ((1 << r)-1)) << (n-r)


def difference(x: int, order: int, n: int) -> int:
    while order:
        step = order & -order
        x ^= rotate(x, step, n)
        order -= step
    return x


def solve(line: Sequence[int], target: Sequence[int]) -> tuple[int, ...]:
    """Difference triangularization followed by expansion in literal lags."""
    n = len(line)
    if n != len(target) or n < 1 or n & (n-1):
        raise ValueError("equal power-of-two periods required")
    if not sum(line) & 1:
        raise ValueError("the source must have odd weight")
    if any(bit not in (0, 1) for bits in (line, target) for bit in bits):
        raise ValueError("expected binary samples")
    u, v = [sum(bit << k for k, bit in enumerate(bits)) for bits in (line, target)]
    polynomial = 1
    mask = 0
    for order in reversed(range(n)):
        if difference(v, order, n) & 1:
            v ^= u
            mask ^= polynomial
        polynomial ^= polynomial << 1
        u ^= rotate(u, 1, n)
    if v:
        raise RuntimeError("difference elimination failed")
    return tuple(mask >> k & 1 for k in range(n))


@cache
def states(n: int, mode: int = 0) -> tuple[int, ...]:
    """Bit i of mode chooses an instruction selector instead of a raw bit."""
    rays, rows = orbit(n)
    result = []
    for x in rows:
        value = 0
        for i, j in enumerate(rays):
            pair = x >> (j-rays[-1])
            bit = shear(instruction(pair)) if mode >> i & 1 else pair >> 2 & 1
            value |= bit << i
        result.append(value)
    return tuple(result)


def toggle(n: int, mode: int) -> tuple[list[int], list[int]]:
    """One period of address n changes and its truth table in address order."""
    data = states(n+1, mode)
    size = 1 << n
    changes = [(x ^ y) >> n for x, y in zip(data[:size], data[1:])]
    table = [0]*size
    for x, v in zip(data, changes):
        table[x & (size-1)] = v
    return changes, table


def gate(table: Sequence[int], a: int, b: int) -> tuple[int, int, int, int]:
    """Fixed values of the other operands and three polarity bits."""
    if not 0 <= a < b or 1 << b >= len(table):
        raise ValueError("two different lower addresses required")
    for context in range(len(table)):
        if context & (1 << a | 1 << b):
            continue
        p, q, r, s = [table[context | (u << a) | (v << b)] for u in range(2) for v in range(2)]
        if p ^ q ^ r ^ s:
            left, right = p ^ q, p ^ r
            return context, left, right, p ^ (left & right)
    raise ValueError("no AND at these addresses")


def readout(n: int, truth: int) -> tuple[int, ...]:
    """Evaluate any Boolean map of n raw bits via the next selector changes."""
    line, _ = toggle(n, 1 << n)
    data = states(n)
    target = [truth >> x & 1 for x in data[:1 << n]]
    return solve(line, target)


def replay(n: int = 10, backend: str = "auto") -> str:
    rays, rows = orbit(n)
    width = 3-rays[-1]
    seed = "0"*(width-1) + "1" + "0"*(10*len(rows))
    name, output = physical(seed, range(0, 5*len(rows), 5), width, backend)
    if tuple(output) != rows:
        raise RuntimeError("native register mismatch")
    for x, y in zip(output, output[1:]):
        for j in rays:
            # Check the linear part using both input A values in the
            # retained physical cone, independently of the translations.
            cone = x >> (j-rays[-1])
            actual = y >> (j-rays[-1])
            flipped = five(cone ^ 2)
            if (actual ^ flipped) & 3 != 2 | shear(instruction(cone)):
                raise RuntimeError("selector mismatch")
    return name


if __name__ == "__main__":
    n, a, b = 8, 0, 5
    line, table = toggle(n, 1 << n)
    context, l, r, z = gate(table, a, b)
    print(f"Mode 0x100, address {n}, operands {a},{b}, context {context:#04x}, signs {l}{r}{z}")
    print(f"Weight {sum(line)} of {len(line)}")
    print("Three-bit example with truth table 0x96:", readout(3, 0x96))
    print(f"All register comparisons match on {replay()}")
