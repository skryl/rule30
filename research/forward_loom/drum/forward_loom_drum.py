"""Replay the Drum queue and the stationary Rule 30 alarm independently."""

from argparse import ArgumentParser
from collections import deque
from functools import lru_cache
from typing import NamedTuple

from research.forward_loom.weave.forward_loom_weave import BLOCK, COMMAND, field

PLATE = (
    0x2D5D84ADBDC243E7C8C2031AD519B8C04E9219225DF1E95C537F883D64B76AF9816CF64EA6521AFF445C2FD63E4ADBA876EF886AFC81F839BDFA6C309DF80B3E1F5AD58F659D7642A4D6125E5D63EB1F8BE,
    0x52578110B1E4F7A40A739A8B072CF9E44FA74489D8E69084919798435812BE59959BCA84C89AEA5B9328CA41780ADBA876EF886AFC81F839BDFA6C309DF80B3E1F5AD58F659D7642A4D6125E5D63EB1F8BE,
)


def frame(*positions):
    return tuple(int(i in positions) for i in range(20))


RULES = {
    0: frame(0),
    1: (0,) * 280,
    19: (0,) * 280,
    2: (0,),
    3: (0,) * 19,
    6: (0,) * 20,
    9: (0,) * 2820,
    11: (0,) * 2820,
    12: frame(0),
    13: frame(5, 10),
    14: frame(7, 10),
}


def tape(a, b, payload):
    if a not in (0, 1) or b not in (0, 1) or set(payload) - set("01"):
        raise ValueError("expected two bits and a binary payload")
    return (*frame(12)[:2], a, b, *frame(12)[4:],
            *(c for d in payload for c in frame(13 + int(d))))


def source(word):
    """Count real commands until the queue empties or a sentinel repeats."""
    q = deque(word)
    n = 0
    seen = False
    while q:
        if n % 20 == 0 and len(q) == 20 and tuple(q) == frame(0):
            if seen:
                return None
            seen = True
        if q.popleft():
            q.extend(RULES.get(n % 20, ()))
        n += 1
    return n


def bridge(a, b):
    return (PLATE[a] & ~(1 << 301)) | ((1 - b) << 301)


def patch(word):
    """Return the literal patch and its width, low site first."""
    n = len(word) // 20 - 1
    if n < 0 or len(word) % 20:
        raise ValueError("expected complete frames including the header")
    commands = "N" * (4 * n) + COMMAND["1"]
    commands += "".join(COMMAND[str(c)] * 9 for c in word[34::20]) + "E"
    x, p = bridge(word[2], word[3]), 13
    for c in commands:
        width, delta, _ = BLOCK[c]
        x = (x << width) | field(c, p)
        p = (p + delta) % 34
    j = 90 + 12609 * n
    for _ in range((j + 1400) // 1401):
        x = (x << 1401) | field("M", p)
        p = (p + 27) % 34
    return x >> 1311, 5919 + 52542 * n


def window(word, radius):
    """Crop the infinite seed to the exact cone plus 43 guard sites."""
    x, width = patch(word)
    r = radius + 43
    for i in range(1, (r - width) // 1401 + 2):
        x |= field("M", (4 - 27 * i) % 34) << (width + 1401 * (i - 1))
    # The block across site 0 has 1,311 cells on its western side.
    x = (x << 1311) | (field("M", 92 % 34) % (1 << 1311))
    lo = -1311
    for i in range(1, max(0, r + lo + 1400) // 1401 + 1):
        x = (x << 1401) | field("M", (92 + 27 * i) % 34)
        lo -= 1401
    return (x >> (-r - lo)) % (1 << (2 * r + 1)), r


@lru_cache(maxsize=1)
def rhythm():
    return tuple((field("M", (2 - r - 27) % 34) >> r) & 1
                 for r in ((-90 - t) % 1401 for t in range(1401)))


class Report(NamedTuple):
    mark: int | None
    first_break: int | None
    song_end: int | None
    veto: bool | None


def ordinary(x, mask):
    return ((x << 1) ^ (x | (x >> 1))) & mask


def replay(word, steps):
    """Run unedited ordinary updates on fixed absolute coordinates."""
    if steps < 0:
        raise ValueError("negative time")
    x, origin = window(word, steps)
    mask = (1 << (2 * origin + 1)) - 1
    clock = rhythm()
    history = 0
    mark = first_break = song_end = veto = None
    for t in range(steps + 1):
        view = x >> origin
        bit = view & 1
        history = ((history << 1) | bit) & 511
        if first_break is None and bit != clock[t % 1401]:
            first_break = t
        if song_end is None and t >= 8 and history == 0b001000101:
            song_end = t
        if mark is None and (view >> 8) & 8191 == 0x7B6:
            mark = t
            # Diagnostic copy of the 76 sites from -43 through +32.
            y = ((x >> (origin - 43)) & ((1 << 76) - 1)) ^ (1 << 63)
            veto = True
            for i in range(33):
                if ((y >> 43) & 1) != clock[(mark + i) % 1401]:
                    veto = False
                y = ordinary(y, (1 << 76) - 1)
        x = ordinary(x, mask)
    return Report(mark, first_break, song_end, veto)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("payload", nargs="?", default="")
    parser.add_argument("--steps", type=int)
    args = parser.parse_args()
    raw = tape(args.a, args.b, args.payload)
    until = 19513 + 186333 * len(args.payload) if args.steps is None else args.steps
    print("Source commands", source(raw))
    print("Rule 30 through tick", until, replay(raw, until))
