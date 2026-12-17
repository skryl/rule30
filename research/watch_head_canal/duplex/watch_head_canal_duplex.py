"""Literal comparator, complete physical receiver and raw Tide windows.

A short upper word supplies the contact in this executable demonstration.
The actual loaded SparseTag clock and all-time conclusions are Lean proofs.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.watch_head_canal.cable.watch_head_canal_cable import tick
from research.watch_head_canal.dual.watch_head_canal_dual import walk
from research.watch_head_canal.ferry.watch_head_canal_ferry import repair
from research.watch_head_canal.oscillator.watch_head_canal_oscillator import KEY, RHYTHM, cold, pin, release

Bits = tuple[int, ...]
Pair = tuple[int, int]
Pairs = tuple[Pair, ...]
HOLD = 0x467


def plate(a: int, b: int) -> int:
    return HOLD | (a << 11) | (b << 12)


def check_cell() -> None:
    """Exhaust the two local tables used by DuplexCell."""
    for a, b in product(range(2), repeat=2):
        for high in range(8):
            z = walk(plate(a, b) | (high << 18), 9)
            assert z & 7 == 4 * ((high & 1) and a == b)
        for low in range(128):
            x = walk(low | (plate(a, b) << 7), 9)
            y = walk(low | (HOLD << 7), 9)
            assert x & 127 == y & 127


def tide(flags: Bits, n: int, bit: int) -> Bits:
    """Build a literal raw word in the Tide promise."""
    if n < 0 or any(b not in (0, 1) for b in (*flags, bit)):
        raise ValueError("Use nonnegative depth and binary symbols.")
    neutral = tuple(b for f in flags for b in (f, 0, 1, *([0] * 11)))
    u, d, e = (tuple(int(i == j) for i in range(14)) for j in (7, 1, 10))
    return neutral + u * ((2+bit)*(n+1)) + d + u * ((2-bit)*(n+1)) + e


def windows(raw: Bits) -> Pairs:
    """Read two disjoint ranges without comparing the two operands."""
    k = 0
    while k+14 <= len(raw) and raw[k+2]:
        k += 14
    flags = raw[:k:14]
    n, r = divmod(len(raw)-k-84, 56)
    if n < 0 or r:
        raise ValueError("Inconsistent Tide length.")
    span = 14*n + 7
    shift = 14 * (n+1 + (flags[0] if flags else 0))
    assert span < shift and k+shift+span <= len(raw)
    lead = ((0, 0),) * sum(flags[1:])
    return lead + tuple(zip(raw[k:k+span], raw[k+shift:k+shift+span], strict=True))


def records(pairs: Pairs, count: int) -> Pairs:
    """Pad with independent low controls or use a demonstration prefix."""
    if count < 0:
        raise ValueError("Negative trial count.")
    return pairs[:count] + ((0, 0),) * max(count-len(pairs), 0)


def panel(pairs: Pairs, lag: int) -> tuple[int, int]:
    """Install an exact aperture for each control pair in reverse order."""
    if lag < 1:
        raise ValueError("The final lag must be positive.")
    n, target = 2*lag, 0
    for a, b in reversed(pairs):
        if a not in (0, 1) or b not in (0, 1):
            raise ValueError("Use binary controls.")
        assert target >> (n-2) == 0
        # The last two bits of the target are forced even for a high
        # register and arbitrary controls. No actual comparison is used.
        lead = repair(HOLD, n-2, 9, target)
        target = lead | (plate(a, b) << (n-2))
        n += 16
    return n, target


@lru_cache(maxsize=32)
def assemble(t: int, word: int, pairs: Pairs, base: int) -> int:
    """Build the complete finite past needed to replay both detectors."""
    if t < 0 or word < 0 or base > 0:
        raise ValueError("Use t >= 0, word >= 0, base <= 0.")
    K = t + len(pairs)
    T = 9*K + 1
    n, target = panel(pairs, 8*t + 1)
    assert n == 16*K + 2
    sender = repair(word, n, t, target) | (word << n)
    seam = 142 + 72*T
    width = 17 + 31*T
    key = (KEY << (width-17)) | sum(
        cold(37+i-(width-17)) << i for i in range(width-17)
    )
    lead = repair(sender, width, T, key)
    ether = sum(cold(38+base+i) << i for i in range(143))
    copies = (seam-base+142)//143
    row = ether * (((1 << (143*copies))-1)//((1 << 143)-1))
    row &= (1 << (seam-base))-1
    return row | (lead << (seam-base)) | (sender << (pin(T)-T-base))


@dataclass(frozen=True)
class Replay:
    ray: int
    date: int
    registers: Bits
    first_loss: int | None
    first_alarm: int | None


def replay(t: int, word: int, pairs: Pairs, head: bool = False,
           change: tuple[int, int] | None = None) -> Replay:
    """Evolve every tick. Diagnostics intervene only at the stated cell."""
    if change is not None and not (
        0 <= change[0] < len(pairs) and change[1] in (0, 1)
    ):
        raise ValueError("Use a valid pair index and operand 0 or 1.")
    K = t + len(pairs)
    T = 9*K + 1
    ray = pin(T) + 7*K + 1
    due = release(T)
    end = due + 32
    base = -end-3
    x = assemble(t, word, pairs, base)
    assert x >> (ray-base) == word
    expected = walk(word, t) & 1
    loss = alarm = None
    stages = []
    for u in range(end+1):
        i, phase = divmod(u-t, 9)
        if 0 <= i <= len(pairs) and phase == 0:
            j = ray + t - 7*i - base
            if i == 0 and head:
                x ^= 1 << j
                expected ^= 1
            stages.append((x >> j) & 1)
            assert stages[-1] == expected
            if i < len(pairs):
                a, b = pairs[i]
                assert x >> (j-18) & ((1 << 18)-1) == plate(a, b)
                if change is not None and i == change[0]:
                    x ^= 1 << (j-7+change[1])
                    a ^= change[1] == 0
                    b ^= change[1] == 1
                expected &= int(a == b)
        if u == T:
            assert x >> (pin(T)-17-base) & 0x1FFFF == KEY
            assert x >> (pin(T)-base) & 1 == expected
        line = x >> (2-base) & 1
        if loss is None and line != RHYTHM >> (u % 11) & 1:
            assert line == 0
            loss = u
        if alarm is None and x >> (-2-base) & 15 == 12:
            alarm = u
        x = tick(x)
    assert loss == (due if expected else None)
    assert alarm == (due+1 if expected else None)
    return Replay(ray, t, tuple(stages), loss, alarm)


if __name__ == "__main__":
    check_cell()
    # A short sender with the same high at contact on all three rows.
    for flags, bit in [((1, 0), 1), ((1, 0), 0), ((1, 1), 0)]:
        trials = records(windows(tide(flags, 0, bit)), 3)
        print(flags, bit, trials, replay(1, 0x14, trials))
