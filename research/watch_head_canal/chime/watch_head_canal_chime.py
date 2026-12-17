"""Write 0110 at run time and compare all sixteen four-site assignments.

Site 1 holds the lowest bit of a 41-bit patch on the stock Canal wall.
All sixteen assignments start in the identical positive initial row.
Only the four specified data cells may be overwritten on tick 170.
"""
from itertools import product
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, permits
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, verify_safe
from research.watch_head_canal.needle.watch_head_canal_needle import age, walk

POSITIVE = 0x1AF8786329C
NEGATIVE = POSITIVE ^ (1 << 32)
FLAG = "0110"
WORDS = tuple("".join(p) for p in product("01", repeat=4))
TAPS = (31, 30, 28, 25)
DATE = 170
SITES = tuple(j+DATE for j in TAPS)


class Result(NamedTuple):
    missed: int
    request: int | None
    packet: int | None
    first_loss: int | None
    lock: int | None


def raw():
    """Check the literal header, generated tape, moving addresses and bits."""
    x = POSITIVE
    assert x >> 38 == 6 == walk(x, 2) >> 38
    assert (x ^ walk(x, 4)).bit_length() == 33
    assert (x >> 32) & 1 == 1
    assert tuple((x ^ walk(x, 2 << j)).bit_length() for j in range(2, 6)) == TAPS
    assert 2*(age(1, FLAG)-age(0, "1")) == DATE
    assert 2*(age(2, "110")-age(0, "1")) == 182
    assert "".join(str((walk(x, DATE) >> (p-1)) & 1) for p in TAPS) == FLAG


def replay(word=None, *, initial=POSITIVE, later=None, limit=1600):
    """Full ordinary light cone. A lock certifies silence for all future time."""
    if word is not None and (word not in WORDS or initial != POSITIVE or later is not None):
        raise ValueError("assignment requires the common unmodified positive input")
    if later is not None and later not in (212, 210):
        raise ValueError("expected one of the two current highs at tick 182")
    row, origin = load(initial, limit)
    saved = [None]*13
    missed = 0
    request = packet = None
    for t in range(limit+1):
        if word is not None and t == DATE:
            before = "".join(str((row >> (origin+j)) & 1) for j in SITES)
            if before != FLAG:
                raise AssertionError(("wrong ordinary field", before))
            for bit, old, j in zip(word, FLAG, SITES, strict=True):
                if bit != old:
                    row ^= 1 << (origin+j)
        if later is not None and t == 182:
            if not (row >> (origin+later)) & 1:
                raise AssertionError(("generated head", later))
            row ^= 1 << (origin+later)
        p = t % 13
        face = (row >> (origin-3)) & 15
        lost = t >= 13 and saved[p] != face >> 3
        if lost or face == BREAK or face != NORMAL[p]:
            if not lost or face != BREAK or packet != t-1 or request != t-8:
                raise AssertionError(("unexpected break", word, t))
            return Result(missed, request, packet, t, None)
        saved[p] = face >> 3
        if t >= 17 and p == 4:
            if (row >> (origin+1)) & 7 != 3 or request is not None:
                raise AssertionError(("port", t))
            if permits((row >> (origin+4)) & 31):
                missed += 1
            else:
                request = t
        if p == 11 and (row >> (origin+1)) & 65535 == PACKET:
            packet = t
        if p == 0 and (row >> (origin+1)) & 2047 in SAFE:
            if request is not None or (word is not None and t < DATE):
                raise AssertionError(("unexpected lock", word, t))
            return Result(missed, None, None, None, t)
        row = step(row)
    raise ValueError("increase replay limit")


if __name__ == "__main__":
    raw()
    verify_safe()
    print("All 16 assignments share x1..41 =", hex(POSITIVE), "at time zero")
    print("Assignments at", DATE, "in tape order", SITES)
    for w in WORDS:
        print(w, replay(w))
    print("Original, no edit", replay())
    print("Different time zero, x33 low", replay(initial=NEGATIVE))
    print("Different time zero, x40 low", replay(initial=POSITIVE ^ (1 << 39)))
    print("Different time zero, x41 low", replay(initial=POSITIVE ^ (1 << 40)))
    for j in (212, 210):
        print("Same time zero, flip at 182", j, replay(later=j))
