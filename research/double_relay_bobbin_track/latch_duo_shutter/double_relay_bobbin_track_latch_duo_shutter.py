"""A phase-114 Flare gate for the two-high test on fourteen-command gaps.

The physical replay uses small beams. It is separate from the symbolic
Duo source replay because the literal Duo times are enormous.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import clock
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def accepted(payload, word, commands):
    """Return the first ranks of high pairs in the actual padded source."""
    samples = [pulse.head for pulse in clock(payload, word, commands, literal=True)]
    return [i for i in range(len(samples)-14) if samples[i] == samples[i+14] == "1"]


def location(t):
    return 1820*t + 2364


def prepare(z, t, a, earlier):
    """z starts on the right-moving ray ending at (t,a).

    The permit is read at (s, a-t+s+k). The rest of the plate needs
    the two moving histories at offsets 0 and 1, strictly before t.
    """
    s, k = earlier
    if not (z > 0 and 0 <= s < t and k >= 0 and 32*t+153 <= a and
            (38+a+39*t) % 143 == 114):
        raise ValueError("need phase 114, positive beam and a strictly earlier read")
    c = d = 0
    y = z
    for j in range(t):
        if j == s:
            u = (y >> k) & 1
        c |= (y & 1) << j
        d |= ((y >> 1) & 1) << j
        y ^= (y >> 1) | (y >> 2)
    width = 31*t+2
    west = bytearray(width)
    shifts = tuple(1 << k for k in range((t-1).bit_length()))
    for j in range(width-1, -1, -1):
        v = c | d
        for r in shifts:
            v ^= v >> r
        off = j-width
        target = bit(114+off) if off < -2 else int(off == -2 and not u)
        if target:
            v ^= (1 << t)-1
        c, d = v, c
        west[j] = 48+(c & 1)
    start = a-t-width
    tail = "".join(str(bit(38+start-j-1)) for j in range(143))
    return Row(west.decode("ascii")+f"{z:b}"[::-1], start, tail)


@dataclass(frozen=True)
class Trial:
    permit: int
    payload: int
    contact: str
    rails: str
    missed: int | None
    double_zero: int | None
    horizon: int


def replay(z, *, flip=None, backend="auto", compact=False):
    """Read two early rays, the complementary rails and all of column two."""
    if flip not in (None, "permit", "payload"):
        raise ValueError("flip must name one of the two contact cells")
    t = 3
    a = 104*t+219 if compact else location(t)
    row = prepare(z, t, a, (1, 3))
    due = t+2*a-3
    change = None if flip is None else (t, a-2 if flip == "permit" else a)
    _, raw = sample(row, [(1, a-t+1+3, 1), (t, a-2, 8), (t+2, a-2, 2)],
                    backend, flip=change)
    u = int(raw[0])
    if raw[1][:2] != f"{1-u}0" or raw[1][3:] != "00000":
        raise ValueError("the source lacks a five-blank beam")
    b = int(raw[1][2])
    _, column = sample(row, [(k, 2, 1) for k in range(due+12)], backend, flip=change)
    missed = next((i for i in range(11, len(column)) if column[i] != column[i-11]), None)
    pair = next((i for i in range(1, len(column)) if column[i-1] == column[i] == "0"), None)
    return Trial(u, b, raw[1], raw[2], missed, pair, due+11)


if __name__ == "__main__":
    for seed in (237, 236, 585, 584):
        print(seed, replay(seed))
    for toggle in ("permit", "payload"):
        print("flip", toggle, replay(584, flip=toggle))
    for x in "01":
        print("Duo", x, accepted("001", "0"*10+x, 1600)[:6])
