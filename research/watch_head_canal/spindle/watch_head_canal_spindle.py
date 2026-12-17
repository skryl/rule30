"""Fifteen tapes on a direct 40-cell Queue patch at unit stride.

Install writes independent input groups. No source step enters the
installer. Ordinary replay uses the source solely for diagnostics.
"""
from argparse import ArgumentParser
from itertools import product

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, permits
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.watch_head_canal.overview.watch_head_canal import SAFE
from research.watch_head_canal.needle.watch_head_canal_needle import Command, Result, age, walk

BASE = 0xD3150A869C
A, B, C = 0x280400280, 0x120244000, 0x7C55080000
U, V = 0x6080000, 0x128000
WORDS = tuple("".join(w) for n in range(4) for w in product("01", repeat=n))


def install(w):
    """Word at x1..40. Each active data pin carries one bit or its complement."""
    if w not in WORDS:
        raise ValueError("expected at most three binary symbols")
    a, b, c = (w+"000")[:3]
    return (BASE ^ (A if a == "0" else 0) ^ (B if b == "1" else 0)
            ^ (C if c == "0" else 0) ^ (U if len(w) in (0, 2) else 0)
            ^ (V if len(w) < 2 else 0))


def commands(w):
    """Through the first marked launch, exhaustion or a repeated state."""
    x = install(w)
    initial = age(0, w)
    k, seen = 0, set()
    while w and (k % 2, w) not in seen:
        phase = k % 2
        seen.add((phase, w))
        t = age(k, w)-initial
        y = walk(x, t)
        if y >> 39 != 1:
            raise AssertionError("moving 10 header")
        site = (walk(x, 1 << (k+1)) ^ x).bit_length()
        yield Command(t, phase, w, site+t, (y >> (site-1)) & 1)
        if phase and w[0] == "1":
            break
        w = w[1:] + ("10" if w[0] == "1" else "")
        k += 1


def edits(w):
    """Single-site edits on separate copies at absolute time and site."""
    for q in commands(w):
        if w in ("100", "101") or (q.phase and q.tape[0] == "1"):
            yield q.time, q.site
    if w in ("100", "101"):
        yield 65, 95
        yield 71, 101
        other = 331 if w == "100" else 83
        yield other, other+30


def outside(w, edit, t):
    """Exhaust every reference band at precision six after one early edit."""
    x = install(w)
    d, j = edit
    if not (0 <= d <= t and j > d):
        raise ValueError("invalid moving-band edit")
    y = walk(walk(x, d) ^ (1 << (j-d-1)), t-d)
    k = (walk(x, 64) ^ x).bit_length()
    return all(y >> k != walk(x, m) >> k for m in range(64))


def replay(w, edit=None, limit=2048):
    """Complete western light cone with ordinary Rule 30 at every tick."""
    row, origin = load(install(w), limit)
    if edit is not None and edit not in edits(w):
        raise ValueError("unlisted diagnostic")
    past = [None]*13
    request = None
    misses = 0
    for t in range(limit+1):
        if edit is not None and edit[0] == t:
            row ^= 1 << (origin+edit[1])
        phase = t % 13
        face = (row >> (origin-3)) & 15
        loss = t >= 13 and face >> 3 != past[phase]
        if face != NORMAL[phase] or loss or face == BREAK:
            if face != BREAK or not loss or request != t-8:
                raise AssertionError((w, t, face, loss, request))
            return Result(misses, request, t, None)
        past[phase] = face >> 3
        if t >= 17 and phase == 4:
            if (row >> (origin+1)) & 7 != 3 or request is not None:
                raise AssertionError(("port", t))
            if permits((row >> (origin+4)) & 31):
                misses += 1
            else:
                request = t
        if phase == 0 and ((row >> (origin+1)) & 2047) in SAFE:
            if request is not None or (edit is not None and edit[0] > t):
                raise AssertionError(("early lock", t))
            return Result(misses, None, None, t)
        row = step(row)
    raise ValueError("increase replay limit")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--edits", action="store_true")
    args = parser.parse_args()
    for word in WORDS:
        print(word or "empty", hex(install(word)), replay(word))
        for command in commands(word):
            print("   ", command)
        if args.edits:
            for change in edits(word):
                print("   ", change, replay(word, change))
