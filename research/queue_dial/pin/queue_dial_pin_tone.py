"""A positive one-cell stop at each scheduled visit. One moving ray per visit.

The offset and phase are precomputed from the command number alone.
Only the first sample can end the run. On a low, the same moving
ray is read a second time to decide whether to append.
"""
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.pin.queue_dial_pin import distance, scale, seed, strip


@lru_cache(maxsize=64)
def probe(n):
    if n < 0:
        raise ValueError("negative command number")
    h = 8**n
    d = distance(3*n+2)
    early = (strip(2*h, d+1) >> d) & 1
    return d, 2*h*early


@dataclass(frozen=True)
class Visit:
    tick: int
    site: int
    alarm: int
    data: int | None
    later: tuple[int, int] | None


def observe(row, p, visits, backend="auto"):
    if visits < 0:
        raise ValueError("negative visits")
    rear = scale(row)
    base = 4
    log = []
    for n in range(visits):
        d, lead = probe(n)
        t, h = base-lead, 8**n
        _, (bit,) = sample(row, [(t, t-d, 1)], backend)
        if bit == "1":
            log.append(Visit(t, t-d, 1, None, None))
            break
        s = t+2*h
        _, (data,) = sample(row, [(s, s-d, 1)], backend)
        log.append(Visit(t, t-d, 0, int(data), (s, s-d)))
        base += h*(24-2*int(data))
        if data == "1":
            for b in p.rules[n % len(p.rules)]:
                base += rear*(4+2*int(b))
                rear *= 8
    return log


if __name__ == "__main__":
    for event in observe(seed("1"), Program(("01", "", "")), 5):
        print(event)
