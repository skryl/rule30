"""Check the gaps between transfers in the Rule 30 eight-tick clock."""
import argparse
from dataclasses import dataclass

from research.general.orbits import orbits
from research.general.rule30.rule30 import Row


LATE, BUSY = 0x4CB3F1163, 0x95AEBB
WIDTH = 13
ALL = (1 << (1 << WIDTH)) - 1
STRIPE = tuple((ALL // ((1 << (1 << i)) + 1)) << (1 << i)
               for i in range(WIDTH))


def exchange(s, i):
    """Toggle coordinate i in every index whose bit is set."""
    m = STRIPE[i % WIDTH]
    k = 1 << (i % WIDTH)
    return ((s & m) >> k) | ((s & ~m) << k)


def forget(s, i):
    return s | exchange(s, i)


def gate(s, i):
    hot = STRIPE[(i+1) % WIDTH] | STRIPE[(i+2) % WIDTH]
    return (s & ~hot) | exchange(s & hot, i)


def earlier(s, h):
    s = forget(forget(s, h+12), h+11)
    for j in reversed(range(11)):
        s = gate(s, h+j)
    return s


def later(s, h):
    for j in range(11):
        s = gate(s, h+j)
    return forget(forget(s, h+11), h+12)


def allowed(high, h, t):
    clock, q, f, a, b, c = (STRIPE[(h+j) % WIDTH] for j in range(6))
    s = clock if t % 8 != 7 else ALL ^ clock
    if t % 8:
        return s
    s &= ~(q ^ f) & (q | ~a)
    return s & (q & (a ^ (b | c)) if high else ~(q & ~a & (b | c)))


def exclude(high):
    """Return the first empty pattern set in a forbidden run.

    Bit coordinates rotate with time. The middle eleven cells advance
    exactly. The two new edge cells can take any values.
    """
    end, distance, right = (64, 4, 12) if high else (128, 2, 24)
    states = [allowed(high, end-t, t) for t in range(end+1)]
    for p in range(0, right+1, distance):
        for t in reversed(range(end)):
            states[t] &= earlier(states[t+1], p+end-t)
            if not states[t]:
                return p, t
        for t in range(end):
            states[t+1] &= later(states[t], p+end-t)
            if not states[t+1]:
                return p, t+1
        for t in range(end+1):
            for j in range(distance):
                states[t] = forget(states[t], p+end-t+j)
    raise AssertionError("a candidate survived the strip check")


def seed(word):
    if word < 0 or word % 8 not in (0, 3, 7):
        raise ValueError("the low three bits must be 000, 011 or 111")
    return Row("11010101" + f"{word:b}"[::-1], -7, "1011111")


@dataclass(frozen=True)
class Round:
    t: int
    prefix: str
    transfer: bool
    data: int
    captured: int
    signal: bool
    alarm: bool
    output: int


def replay(word, rounds, flip=None, backend="auto"):
    """Read sites −1 through 5 directly, with one optional transfer edit."""
    if rounds < 1 or flip is not None and not 0 <= flip < rounds:
        raise ValueError("choose a positive duration and a round inside it")
    edit = (8*flip+4, 2) if flip is not None else None
    name, rows = orbits.sample(seed(word), [(t, -1, 7) for t in range(8*rounds+1)],
                               backend=backend, flip=edit)
    signal = [r[:3] == "111" for r in rows]
    alarm = [r[1:4] == "000" for r in rows]
    events = []
    for i in range(rounds):
        t = i*8
        prefix = rows[t][2:]
        q, f, a, b, c = map(int, prefix)
        assert q == f and (q or not a)
        transfer = bool(q and not a and (b or c))
        if i == flip and not transfer:
            raise ValueError(f"round {i} is not a transfer")
        value = int(rows[t+4][3])
        u = int(not a and not b and c)
        result = (1 - q*u) ^ int(i == flip)
        assert rows[t+8][2:4] == str(result)*2
        assert rows[t+7][1:4] == "00" + str(result)
        assert signal[t:t+8] == [False]*6 + [bool(q & (a ^ (b | c))), False]
        assert alarm[t:t+8] == [False]*7 + [not result]
        if transfer:
            assert value == b == (result ^ int(i == flip))
        events.append(Round(t, prefix, transfer, b, value, signal[t+6], alarm[t+7], result))
    for i in range(rounds):
        if i >= 16:
            assert any(e.transfer for e in events[i-16:i+1])
        if i >= 8:
            assert not all(e.signal for e in events[i-8:i+1])
    return name, events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", type=lambda s: int(s, 0), nargs="?", default=LATE)
    parser.add_argument("--rounds", type=int, default=26)
    parser.add_argument("--flip", type=int, help="invert site 2 after the capture in this round")
    parser.add_argument("--check", action="store_true", help="also check both strip exclusions")
    args = parser.parse_args()
    if args.check:
        for high in (False, True):
            p, t = exclude(high)
            print("Nine high sums" if high else "Seventeen missed transfers",
                  f"excluded at tick {t}, sites {p} through {p+12}.")
    try:
        runner, events = replay(args.word, args.rounds, args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(runner, "  round  tick   qqABC  transfer  sum  alarm  next")
    for i, e in enumerate(events):
        link = str(e.captured) if e.transfer else "-"
        print(f"{i:14d} {e.t:5d}   {e.prefix}     {link}       {int(e.signal)}     "
              f"{int(e.alarm)}      {e.output}", "*" if args.flip == i else "")
