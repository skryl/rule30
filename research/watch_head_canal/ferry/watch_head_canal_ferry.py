"""Exact Ferry register and small end-to-end Rule 30 replays.

The upper word here is a toy sender. The full SparseTag application
and infinite-time claims are in WatchHeadCanalFerry*.lean.
"""
from dataclasses import dataclass

from research.watch_head_canal.cable.watch_head_canal_cable import tick
from research.watch_head_canal.dual.watch_head_canal_dual import walk
from research.watch_head_canal.oscillator.watch_head_canal_oscillator import KEY, RHYTHM, cold, pin, release

FREE = (1, 1, 1, 2, 1, 0, -1, 0, -1, 0, -1, -2)
PLATE = 0x4F5D7
CYCLE = 0xFED54093F9141E321FA8A47C3D75E4


def wall(j: int) -> int:
    """The bit immediately below the register is exceptional."""
    return 0 if j == -1 else (CYCLE >> ((-2-j) % 120)) & 1


def check_cell() -> None:
    assert sum(wall(i-22) << i for i in range(22)) == PLATE
    for k in range(121):
        x = sum(wall(-23-k+i) << i for i in range(23))
        assert walk(x, 11) & 1 == wall(-9-k)
    for high in range(512):
        z = walk(PLATE | (high << 22), 4) % (1 << 22)
        for echo in (0, 1):
            next_word = walk(z | (echo << 22), 7) & 511
            assert next_word == 19 + 256*(high & 1)
            assert walk(next_word, 4) & 1 == high & 1


def repair(high: int, width: int, ticks: int, target: int) -> int:
    """Force the low window in the frame moving right at speed one."""
    z = target
    mask = (1 << width)-1
    for t in reversed(range(ticks)):
        prev = walk(high, t) & 3
        for j in reversed(range(width)):
            prev = (prev << 1) | (((z >> j) & 1) ^ bool(prev & 3))
        z = prev & mask
    assert walk(z | (high << width), ticks) & mask == target
    return z


def assemble(K: int, u: int, word: int, base: int) -> int:
    """Install ray q and pick a sample at 4u, preserving its upper data."""
    if not 0 <= u <= K or word < 0 or base > 0:
        raise ValueError("Use 0 <= u <= K, word >= 0 and base <= 0.")
    T = 11*K + 4
    k, r = K-u, 7*u
    # In the moving frame, the two upper segments have total width
    # 14K+8 for every u. The last four ticks use the top eight bits.
    live = sum(wall(i) << (14*k+8+i) for i in range(-14*k-8, 0))
    live |= walk(word, 4*u) << (14*k+8)
    low = repair(live, 2*r, 11*k+4, 0)
    channel = (low | (live << (2*r))) % (1 << (14*K+8))
    sender = repair(word, 14*K+8, 4*u, channel) | (word << (14*K+8))

    seam = 142+72*T
    width = 17+31*T
    target = (KEY << (width-17)) | sum(
        cold(37+i-(width-17)) << i for i in range(width-17)
    )
    lead = repair(sender, width, T, target)
    ether = sum(cold(38+base+i) << i for i in range(143))
    copies = (seam-base+142)//143
    row = ether*(((1 << (143*copies))-1)//((1 << 143)-1))
    row &= (1 << (seam-base))-1
    return row | (lead << (seam-base)) | (sender << (pin(T)-T-base))


@dataclass(frozen=True)
class Replay:
    ray: int
    sample: int
    stages: tuple[int, ...]
    first_loss: int | None
    first_alarm: int | None


def replay(K: int, u: int, word: int, flip: int | None = None, fresh: bool = False) -> Replay:
    """Run unmodified unless a relay flip or repeated suffix override is requested."""
    T = 11*K+4
    q = pin(T)+3*K+4
    m = q+4*u
    k = K-u
    due = release(T)
    end = due+32
    base = -end-3
    x = assemble(K, u, word, base)
    if flip is not None and not 0 <= flip <= k:
        raise ValueError("The relay index is outside this chain.")
    loss = alarm = None
    stages = []
    expected = walk(word, 4*u) & 1
    for t in range(end+1):
        i, phase = divmod(t-4*u, 11)
        if 0 <= i <= k and phase == 0:
            j = m-3*i-base
            if i == flip:
                x ^= 1 << j
                expected ^= 1
            stages.append((x >> j) & 1)
            assert stages[-1] == expected
            assert x >> (j-8) & 255 == 19
        if t == T:
            assert x >> (pin(T)-17-base) & 0x1FFFF == KEY
            assert x >> (pin(T)-base) & 1 == expected
        line = x >> (2-base) & 1
        if loss is None and line != RHYTHM >> (t % 11) & 1:
            assert line == 0
            loss = t
        if alarm is None and x >> (-2-base) & 15 == 12:
            alarm = t
        x = tick(x)
        if fresh and 0 <= i < k:
            j = m-3*i+FREE[phase+1]-base
            replacement = 0xF8C4A190 ^ (t << 1) ^ ((x >> j) & 1) ^ 1
            x = (x % (1 << j)) | (replacement << j)
    assert loss == (due if expected else None)
    assert alarm == (due+1 if expected else None)
    return Replay(q, 4*u, tuple(stages), loss, alarm)


if __name__ == "__main__":
    check_cell()
    for u in range(3):
        for b in (0, 1):
            word = 0xCA31E2
            word ^= (walk(word, 4*u) & 1) ^ b
            print(replay(2, u, word))
