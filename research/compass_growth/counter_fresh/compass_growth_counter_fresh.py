"""One full fresh-source round with two real calibration scans."""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_scale.compass_growth_counter_scale import backward, forward, step
from research.compass_growth.counter_stop.compass_growth_counter_stop import Config
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


def level(m):
    return 4*max(1, (5*m+3)//4)+2


def advance(word, ticks):
    """Full finite orbit. Bit zero follows the leftmost occupied ray."""
    for _ in range(ticks):
        word = (word << 2) ^ ((word << 1) | word)
    return word


def scan(word, p):
    """Nearest occupied ray below the initial edge after p ticks."""
    below = word & ((1 << (2*p))-1)
    if not below:
        raise AssertionError("missing returning edge")
    return 2*p+1-below.bit_length()


@dataclass(frozen=True)
class Event:
    tick: int
    config: Config
    direction: int
    flag: int
    written: int


@dataclass(frozen=True)
class Round:
    period: int
    ray: int
    auxiliary: int
    start: int
    seed: Row
    events: tuple
    lag: int
    post: Row
    target: int
    successor: Config
    next_power: int


def round_from(row, m, v, *, flip=False):
    """Run from a finite upper word with its leftmost high bit at row.start.

    Return at the completed auxiliary write, including the entire finite
    post-write row. The next calibration requires 2**next_power ticks.
    """
    s = row.start
    if m < 1 or not 0 <= v <= 2*m+1:
        raise ValueError("need positive mass and valid copying offset")
    if (s > 0 or row.left != "0" or row.right != "0" or not row[s]
            or "1" in row.data[1-s:]):
        raise ValueError("need a leftmost one and blank upper side beyond ray zero")
    word = int(cone(row, s, 1)[::-1], 2)
    p = 1 << (level(m)-s)
    word = advance(word, p)
    first = scan(word, p)
    word = advance(word, p)
    second = scan(word, 2*p)
    ray, aux = s-first, s-second
    f = (first-1)//2
    lag = (second-1)//2-f+1
    launch = (6*m-1)*p+f-v
    if launch <= 2*p or lag < 1 or not aux < ray:
        raise AssertionError("calibration")
    word = advance(word, launch-2*p)
    edge = s-2*launch
    seed = Row(f"{word:b}"[::-1], edge)
    events = []
    c = backward(m, v)
    tick = 0
    while True:
        i = ray-edge
        old = word >> i & 1
        flag = word >> (i+2) & 1
        rest = word >> (i+1)
        tip = ray+(rest & -rest).bit_length()
        if tip <= ray or (s-tip) % 2 or (word >> (tip-edge) & 3) != 3:
            raise AssertionError(("marker", tick, tip))
        left = f-(s-tip)//2
        seen = backward(m, left) if old else forward(m, 2*m+m//2-left)
        later = advance(word, 1)
        new = later >> (i+2) & 1
        if seen != c or old ^ flag != new:
            raise AssertionError(("live register or write", tick, c, seen))
        events.append(Event(tick, c, old, flag, new))
        if not old and new:
            low = word >> (aux-edge) & 1
            word = advance(later, lag-1)
            edge -= 2*lag
            if not edge < aux < 0 or (word >> (aux-edge) & 1) == low:
                raise AssertionError("auxiliary write")
            if flip:
                word ^= 1 << (aux-edge)
            post = Row(f"{word:b}"[::-1], edge)
            b = 1-post[aux]
            target = 3*m//2+b
            successor = Config("correct" if b else "testY", 0, 3*m//2)
            if (step(c) == successor) == flip:
                raise AssertionError("wrong alternate label")
            return Round(p, ray, aux, launch, seed, tuple(events), lag, post, target,
                         successor, level(target)-edge)
        wait = p-2*m-m//2 if old and not new else 1
        word = advance(later, wait-1)
        edge -= 2*wait
        tick += wait
        c = step(c)


def replay(x, y, *, flip=False):
    if min(x, y) < 0:
        raise ValueError("negative register")
    return round_from(Row("1"), x+y+1, 2*y+1, flip=flip)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    a = replay(args.x, args.y, flip=args.flip)
    print("period", a.period, "first instruction", a.start, "taps", a.ray, a.auxiliary)
    for e in a.events:
        print(e.tick, e.config, "zero", e.flag, "write", e.written)
    print("completed selector at", a.events[-1].tick+a.lag,
          "value", a.post[a.auxiliary], "target", a.target, a.successor)
    print("next calibration starts after 2**"+str(a.next_power), "ticks")
