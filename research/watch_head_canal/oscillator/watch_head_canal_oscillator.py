"""Literal Rule 30 replay for the independent Cable oscillator.

A toy sender exercises the actual receiver geometry.  The much larger
SparseTag source and the infinite-time claims are checked separately in
Lean.  No intervention is used unless a diagnostic flip is requested.
"""

from dataclasses import dataclass
from functools import lru_cache

from research.watch_head_canal.cable.watch_head_canal_cable import ambient, emit, tick


FLARE = 0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7
RHYTHM = 0x7DE
KEY = 9937


def cold(i: int) -> int:
    """Flare cell at coordinate i of its period-143 reference row."""
    return (FLARE >> (i % 143)) & 1


def pin(T: int) -> int:
    return 159 + 104*T


def release(T: int) -> int:
    """Expected first lost high in the positive run."""
    return 209*T + 314


@lru_cache(maxsize=8)
def receiver(T: int) -> int:
    """Finite patch starting at 142+72T, strictly below 159+103T."""
    if T <= 0 or T % 4:
        raise ValueError("Use a positive release time divisible by four.")
    width = 17 + 31*T
    # East-moving frame with index zero at the terminal pin at tick T.
    z = (KEY << (width-17)) | sum(
        cold(37+i-(width-17)) << i for i in range(width-17)
    )
    mask = (1 << width) - 1
    for t in reversed(range(T)):
        j = 1-2*(T-t)
        prev = ambient(t, j) | (ambient(t, j+1) << 1)
        for k in reversed(range(width)):
            prev = (prev << 1) | (((z >> k) & 1) ^ bool(prev & 3))
        z = prev & mask
    return z


def assemble(word: int, u: int, T: int, base: int):
    """Pack an initial row with its low site at base."""
    if T < 30*u or base > 0:
        raise ValueError("Need 30u ≤ T and base ≤ 0.")
    sender = emit(word, u)
    low = 142+72*T
    seam = pin(T)-T
    home = pin(T)+T-1
    # Fill the entire western part of the cone with intact Flare.
    period = sum(cold(38+base+i) << i for i in range(143))
    copies = (low-base+142)//143
    row = period*(((1 << (143*copies))-1)//((1 << 143)-1))
    row &= (1 << (low-base))-1
    row |= receiver(T) << (low-base)
    row |= sum(ambient(0, i-home) << (i-base) for i in range(seam, home+sender.low))
    row |= sender.data << (home+sender.low-base)
    return row, sender.pulse


@dataclass(frozen=True)
class Replay:
    head: int
    received: int
    missing: int | None
    alarm: int | None


def replay(word: int, u=4, T=120, flip=None, extra=32) -> Replay:
    """Test the actual stationary bit and the actual four-cell alarm."""
    if flip is not None and not u <= flip <= T:
        raise ValueError("A diagnostic flip must be in transit.")
    if extra < 1:
        raise ValueError("Include at least the tick after the loss.")
    due = release(T)
    horizon = due+extra
    base = -horizon-3
    row, head = assemble(word, u, T, base)
    received = None
    missing = None
    alarm = None
    history = 0
    for t in range(horizon+1):
        if t == flip:
            row ^= 1 << (pin(T)+T-t-base)
        if t == u:
            observed = (row >> (pin(T)+T-u-base)) & 1
            assert observed == head ^ (flip == u)
        if t == T:
            assert (row >> (pin(T)-17-base)) & 0x1FFFF == KEY
            received = (row >> (pin(T)-base)) & 1
            assert received == head ^ (flip is not None)
        band = (row >> (-2-base)) & 31
        bit = band >> 4
        if missing is None:
            if bit != ((RHYTHM >> (t % 11)) & 1):
                assert t >= 11 and bit == 0 and (history >> 10) & 1
                missing = t
        history = ((history << 1) | bit) & 2047
        if alarm is None and (band & 15) == 12:
            alarm = t
        row = tick(row)
    assert missing == (due if received else None)
    assert alarm == (due+1 if received else None)
    return Replay(head, received, missing, alarm)


if __name__ == "__main__":
    for seed in (0x583C, 0x583D):
        print(f"{seed:#x}        {replay(seed)}")
        print(f"{seed:#x} edited {replay(seed, flip=4)}")
