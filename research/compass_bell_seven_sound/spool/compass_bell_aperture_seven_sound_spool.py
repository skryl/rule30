"""Direct Rule 30 replay of Spool. The alarm uses only sites -3 through 0."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell_seven_sound.stride.compass_bell_aperture_seven_sound_stride import seed as place


def read_input(word):
    r, extra = divmod(len(word), 4)
    if extra > 1 or word != "1010" * r + "0" * extra or word == "0":
        raise ValueError("expected empty, (1010)^r or (1010)^r 0 for positive r")
    return r, extra


def seed(word, low=0):
    """The Stride layout with 3r intervals of approach and r of return."""
    r, extra = read_input(word)
    return place("10" * (3*r - 1) + "11" if extra else "10" * (3*r), r, low)


@dataclass(frozen=True)
class Sample:
    time: int
    site: int
    phase: int
    head: int | None
    printed: str
    tape: str
    duration: int
    shift: int


@dataclass(frozen=True)
class Result:
    word: str
    samples: tuple[Sample, ...]
    alarm: int | None
    edit: tuple[int, int] | None
    through: int


def local(row, low, b):
    phase = row >> (b-2-low) & 3
    h = row >> (b+6-low) & 1
    s = row >> (b+5-low) & 1
    u = row >> (b+7-low) & 1
    left = row >> (b+4-low) & 1
    mark = (not (h and u), h, not (h and s), h)[phase]
    lock = (not h, not s, not h, left)[phase]
    return phase, h, s, not phase and not u, mark, lock


def spatial(row, low, b):
    """The passive tape reconstruction. It never selects a cursor step."""
    phase = local(row, low, b)[0]
    i, d = b // 533, 0
    while True:
        j = b + 533*d
        if j > low + row.bit_length() + 533:
            raise ValueError("missing tape marker")
        _, _, _, _, mark, lock = local(row, low, j)
        if mark:
            break
        d += 1
    if lock:
        if d == 0:
            return "0" * (1 - phase % 2) + "10" * i
        if not phase:
            return "10" * (2*d) + "0" + "10" * i
        return ("0" * (phase % 2) + "10" * (2*d - (1 if phase != 3 else 2))
                + "0" + "10" * (i + 1))
    if d % 2:
        raise ValueError("odd packet spacing")
    return "0" * (phase % 2) + "10" * (d // 2 - int(phase == 3))


def sample(row, low, b, t):
    phase, h, s, empty, _, _ = local(row, low, b)
    tape = spatial(row, low, b)
    if (not tape) != empty or (tape and int(tape[0]) != h):
        raise ValueError("raw pin disagreement")
    if empty:
        return Sample(t, b, phase, None, "", tape, 0, 0)
    pair = f"{h}{s}" if h and not s else ""
    duration = (5, 6, 6, 9 if h else 1660)[phase]
    shift = 533 if phase == 3 and not h else 0
    return Sample(t, b, phase, h, pair, tape, duration, shift)


def replay(word, flip=None, limit=None):
    """Optional diagnostic on an ordinary write at lap flip, starting at zero."""
    r, extra = read_input(word)
    if flip is not None and (extra or not 0 <= flip < 2*r):
        raise ValueError("expected a write index on a halting input")
    if limit is None:
        limit = 259 + 6708*r
    if limit < 0:
        raise ValueError("negative tick limit")
    edit = None if flip is None else (235 + 1677*flip, 533*flip + 6)
    low = -limit - 10
    row = seed(word, low)
    at, site = 235, 0
    samples, alarm = [], None
    for t in range(limit + 1):
        if edit and t == edit[0]:
            row ^= 1 << (edit[1] - low)
            if flip == 0:
                # This check is a veto, with no live queue at distance zero.
                at = None
        if alarm is None and (row >> (-3 - low)) & 15 == 4:
            alarm = t
        if t == at:
            s = sample(row, low, site, t)
            samples.append(s)
            at = t + s.duration if s.tape else None
            site += s.shift
        row = (row << 1) ^ (row | (row >> 1))
    return Result(word, tuple(samples), alarm, edit, limit)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="10101010")
    p.add_argument("--flip", type=int)
    p.add_argument("--limit", type=int)
    args = p.parse_args()
    r = replay(args.word, args.flip, args.limit)
    print("tick  site  phase  head  append  tape")
    for s in r.samples[:28]:
        print(s.time, s.site, s.phase, s.head, s.printed or "ε", s.tape or "ε")
    if len(r.samples) > 28:
        print("further commands", len(r.samples) - 28)
    if r.edit:
        print("one diagnostic change at tick and site", r.edit)
    print("checked through tick", r.through)
    print("first 0010 at sites -3 through 0", r.alarm)


if __name__ == "__main__":
    main()
