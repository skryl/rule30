"""Direct seven-input Queue patch with a self-timed period-13 break.

The first three switches alone install the input. Commands, edits
and all timing checks below are diagnostics on fresh copies.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, permits
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.watch_head_canal.overview.watch_head_canal import SAFE

BASE = 0x56064EFBAFA9C
WORDS = ("", "0", "1", "00", "01", "10", "11")
EDITS = {
    "1": ((42, 84),),
    "01": ((6, 48),),
    "10": ((0, 44), (82, 124), (94, 135), (82, 119), (94, 131), (118, 155)),
    "11": ((82, 124),),
}


def install(w):
    """Return the word at x1..51, least significant cell first."""
    if w not in WORDS:
        raise ValueError("expected at most two binary symbols")
    a = int(w[:1] or 0)
    b = int(w[1:] or (not w))
    return BASE ^ (a << 43) ^ (b << 41) ^ ((len(w) < 2) << 39)


def age(k, w):
    body = sum((1+int(b)) << i for i, b in enumerate(w))
    return (2*body+5) << k


def walk(x, t):
    for _ in range(t):
        x ^= (x >> 1) | (x >> 2)
    return x


class Command(NamedTuple):
    time: int
    phase: int
    tape: str
    site: int
    bit: int


def commands(w):
    """Through the first occupied mark, exhaustion or a repeated state."""
    x = install(w)
    initial = age(0, w)
    k = 0
    seen = set()
    while w and (k % 2, w) not in seen:
        phase = k % 2
        seen.add((phase, w))
        t = 2*(age(k, w)-initial)
        y = walk(x, t)
        if y >> 49 != 2:
            raise AssertionError("moving 01 header")
        site = (walk(x, 2 << (k+1)) ^ x).bit_length()
        yield Command(t, phase, w, site+t, (y >> (site-1)) & 1)
        if phase and w[0] == "1":
            break
        w = w[1:] + ("01" if w[0] == "1" else "")
        k += 1


class Result(NamedTuple):
    misses: int
    request: int | None
    first_loss: int | None
    lock: int | None


def replay(w, edit=None, limit=2048):
    """Full ordinary cone, reading the four cells and lag on every tick."""
    if edit is not None and edit not in EDITS.get(w, ()):
        raise ValueError("unlisted diagnostic")
    row, origin = load(install(w), limit)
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
            for change in EDITS.get(word, ()):
                print("   ", change, replay(word, change))
