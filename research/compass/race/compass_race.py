"""Competing physical contacts on the exact Ring and Queue initial patches."""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.tally.compass_tally import period
from research.general.orbits.orbits import sample, cone
from research.general.rule30.rule30 import Program

RING = (1, 3, 5, 7, 9)
QUEUE = (1, 3, 7)


@dataclass(frozen=True)
class Result:
    opened: tuple[int, ...]
    distances: tuple[int, ...]
    winner: int
    pop: int
    confirmed: int


def ray(a, t):
    return -2+2*a-t


def address(p, r, j):
    return r+1+(j-7-110*((r-p-8) % 26//2)) % 143


def observe(x, u, *, base=0, begin=0, stop=6, mode="ring", backend="auto"):
    """Watch all sites forward from begin. There are no tap positions here."""
    if mode not in ("ring", "queue") or u < 1 or min(base, begin) < 0:
        raise ValueError("need a layout, positive spacing and nonnegative times")
    cs, cycle = (RING, 16) if mode == "ring" else (QUEUE, 8)
    if begin > base+u:
        raise ValueError("past earliest opening")
    deadline = base+(cs[-1]+cycle)*u
    left, right = -2*deadline-4, stop+2*deadline+144
    data = int(cone(x, left, right)[::-1], 2)
    log, openings, hits = {}, {}, {}

    def bit(i):
        if not left+t <= i < right-t:
            raise AssertionError("outside cone")
        value = data >> (i-left-t) & 1
        log[t, i, 1] = str(value)
        return value

    for t in range(deadline):
        if t >= begin:
            for n in cs:
                if n in hits:
                    continue
                if n not in openings:
                    station = base+stop+u*n
                    ready = bit(station)
                    if mode == "ring":
                        ready ^= bit(station+143)
                    if not ready:
                        continue
                    openings[n] = t
                a = openings[n]
                site = ray(a, t)
                first, second = bit(site-1), bit(site)
                if (first, second) != (0, 1):
                    hits[n] = 2*(t-a)+second
            if len(hits) == len(cs):
                break
        data ^= (data >> 1) | (data >> 2)
    if len(hits) != len(cs):
        raise AssertionError("incomplete contest")
    winner = max(hits, key=hits.get)
    if list(hits.values()).count(hits[winner]) != 1:
        raise AssertionError("contact tie")
    a = openings[winner]
    if t >= a+cycle*u:
        raise AssertionError("next opening could have passed")
    if mode == "ring":
        for j in (15, 69, 85, 119, 142):
            old = address(ray(a, t), 6+t, j)
            if bit(old) != int(sample(x, [(a, a+j, 1)], backend)[1][0]):
                raise AssertionError("incorrect transport")
    windows = sorted(log)
    device, actual = sample(x, windows, backend)
    if any(log[w] != val for w, val in zip(windows, actual, strict=True)):
        raise AssertionError("sensor mismatch")
    return device, Result(tuple(openings[n] for n in cs), tuple(hits[n] for n in cs),
                          winner, a, t)


def span(x, result, stop=6, mode="ring", backend="auto"):
    """Take a single current-row measurement on the full orbit."""
    t = result.confirmed
    p = ray(result.pop, t)
    lo, hi = x.start-t-1, stop+t+1
    _, (data,) = sample(x, [(t, lo, hi-lo+143)], backend)
    left = lo+data.index("1")
    if mode == "ring":
        r = lo+next(i for i in range(hi-lo-1, -1, -1) if data[i] != data[i+143])
    else:
        r = lo+data.rindex("1")
    return p-left, (p+r+2-stop)//2


def replay(mode, word, backend="auto"):
    """One contest. The Queue program is a single empty appendant."""
    if mode == "ring":
        if not word:
            raise ValueError("Ring emptiness is read directly at ray 2")
        x, u, stop = ring.encode(word, backend), ring.P, 6
        winner = 15-ring.digit(word[0], word[1:2])
        target = 64*ring.launch(1, word[1:])
    elif mode == "queue":
        p = Program(("",))
        x = queue.encode(p, word, backend)
        length = len(queue.header(p))
        u, stop = 16*period(length), length+1
        winner = {"": 7, "0": 3, "1": 1}[word[:1]]
        target = 2*u*queue.launch(3, word[1:])
    else:
        raise ValueError("unknown mode")
    device, result = observe(x, u, mode=mode, stop=stop, backend=backend)
    width, origin = span(x, result, stop, mode, backend)
    if (width, origin, result.winner) != (target, u*winner, winner):
        raise AssertionError(("wrong pop", width, origin, result))
    return device, result, width


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("ring", "queue"))
    parser.add_argument("word")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.mode, args.word, args.backend))
