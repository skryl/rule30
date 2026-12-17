"""Compile one raw-cell receiver, then replay from ordinary Rule 30 seeds."""

from collections.abc import Sequence
from dataclasses import dataclass
from functools import cache, reduce
from operator import xor

from research.transit.instruction.transit_instruction import orbit, physical
from research.transit.lag.transit_lag import gate


def advance(x: int, ticks: int) -> int:
    for _ in range(ticks):
        x ^= x >> 1 | x >> 2
    return x


@dataclass(frozen=True)
class Source:
    rays: tuple[int, ...]
    phases: tuple[int, ...]

    def inputs(self, carry: int) -> tuple[int, ...]:
        """Return phase indices in raw low-word order for this carry."""
        if carry not in (0, 1):
            raise ValueError("carry must be binary")
        phase = [-1]*(len(self.phases)//2)
        for k, x in enumerate(self.phases):
            if x & 1 == carry:
                value = sum((x >> (j-self.rays[-1]) & 1) << i
                            for i, j in enumerate(self.rays[:-1]))
                phase[value] = k
        if -1 in phase:
            raise RuntimeError("raw words failed to enumerate")
        return tuple(phase)


@cache
def source(n: int) -> Source:
    """All phases of the one-cell source through the level-n ray."""
    rays, _ = orbit(n+1)
    x = 1 << -rays[-1]
    rows = []
    for _ in range(1 << (n+1)):
        rows.append(x)
        x = advance(x, 1)
    if x != rows[0]:
        raise RuntimeError("source did not return")
    return Source(rays, tuple(rows))


def integral(u: int, mask: int) -> int:
    """Exclusive prefix XOR, with tick zero in the low bit."""
    v = u << 1
    step = 1
    while step < mask.bit_length():
        v ^= v << step
        step *= 2
    return v & mask


def difference(order: int) -> int:
    """Coefficients of (1+x)^order mod 2."""
    result = 1
    while order:
        step = order & -order
        result ^= result << step
        order -= step
    return result


def lines(src: Source, phases: Sequence[int]) -> list[tuple[int, int]]:
    """Boundary and next-right time streams, through the deadline inclusive."""
    t = len(src.phases)
    mask = (1 << (t+1))-1
    a, b = (sum((x >> i & 1) << k for k, x in enumerate(src.phases)) for i in (0, 1))
    return [((a | a << t) >> k & mask, (b | b << t) >> k & mask) for k in phases]


def column(bank: list[tuple[int, int]], coeff: int) -> int:
    return (reduce(xor, (a for a, _ in bank), 0) & coeff).bit_count() & 1


def push(bank: list[tuple[int, int]], bit: int, mask: int) -> list[tuple[int, int]]:
    out = []
    for a, b in bank:
        middle = integral(a | b, mask) ^ (mask if bit else 0)
        out.append((integral(a | middle, mask), middle))
    return out


@dataclass(frozen=True)
class Receiver:
    # Program bits appear in order from the source toward the target.
    bits: tuple[int, ...]

    def seed(self, row: int) -> int:
        for bit in self.bits:
            row = row << 2 | bit << 1
        return row

    def table(self, src: Source, phases: Sequence[int]) -> tuple[int, ...]:
        return tuple(advance(self.seed(src.phases[k]), len(src.phases)) & 1 for k in phases)


def compile_receiver(src: Source, phases: Sequence[int], order: int | None = None) -> Receiver:
    """Make the XOR of the indicated outputs odd. No postprocessing at runtime.

    Prefer the largest usable derivative. Extend the source by one program
    cell and one blank at each step, retaining the nonzero derivative.
    """
    t = len(src.phases)
    mask = (1 << (t+1))-1
    if any(not 0 <= k < t for k in phases):
        raise ValueError("phase index outside a single period")
    bank = lines(src, phases)
    if order is not None and not 1 <= order <= t//2:
        raise ValueError("order outside the difference basis")
    for order in range(t//2, 0, -1) if order is None else [order]:
        coeff = difference(order)
        if column(bank, coeff):
            break
    else:
        raise ValueError("no nonzero test on the lower phase bits")
    code = []
    for _ in range(t-order):
        coeff ^= coeff << 1
        zero = push(bank, 0, mask)
        bit = 1 ^ column(zero, coeff)
        bank = push(bank, 1, mask) if bit else zero
        if not column(bank, coeff):
            raise RuntimeError("derivative split failed")
        code.append(bit)
    return Receiver(tuple(code))


def program(n: int, m: int, upper: int = 0) -> tuple[Receiver, tuple[int, ...]]:
    """Use m low input bits. Bits m through n have fixed values in upper."""
    if not 0 <= m <= n or not 0 <= upper < 1 << (n+1-m):
        raise ValueError("invalid gate width or padding")
    src = source(n)
    words = src.inputs(upper >> (n-m))
    start = upper << m & ((1 << n)-1)
    phases = words[start:start+(1 << m)]
    return compile_receiver(src, phases, (1 << n)-(1 << m)+1), phases


def replay(n: int = 7, m: int = 6, upper: int = 0, backend: str = "auto") -> str:
    """Pack disjoint cones of all inputs and compare their entire responses."""
    src = source(n)
    rx, phases = program(n, m, upper)
    t = len(src.phases)
    width = 2*len(rx.bits)+1-src.rays[-1]
    stride = width+2*t
    inputs = [rx.seed(src.phases[k]) for k in phases]
    seeds = "".join(f"{row:0{stride}b}"[::-1] for row in inputs)
    name, (rows,) = physical(seeds, (t,), len(seeds)-2*t, backend)
    observed = [(rows >> (i*stride)) & ((1 << width)-1) for i in range(len(inputs))]
    if observed != [advance(x, t) for x in inputs]:
        raise RuntimeError("receiver mismatch")
    if [r >> (2*len(rx.bits)) for r in observed] != [src.phases[k] for k in phases]:
        raise RuntimeError("source was not preserved")
    if sum(observed) % 2 != 1:
        raise RuntimeError("expected odd output weight")
    return name


if __name__ == "__main__":
    for n in (4, 6, 8):
        m = n-1
        src = source(n)
        rx, phases = program(n, m)
        table = rx.table(src, phases)
        print(f"{m} bits, {2*len(rx.bits)} receiver cells, {len(src.phases)} ticks, "
              f"weight {sum(table)} of {len(table)}")
        print(f"Gate on bits 0,{m-1} with context and signs {gate(table, 0, m-1)}")
        if m == 3:
            print("Program", "".join(map(str, rx.bits)))
            print("Outputs", "".join(map(str, table)))
    print(f"All native comparisons match on {replay(n, m)}")
