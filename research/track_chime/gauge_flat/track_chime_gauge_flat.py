"""External replay using maximal constant streaks on Rule 30 rays."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.track_chime.flights.track_chime_flights import pack
from research.track_chime.ribbon.track_chime_ribbon import install


class Limit(Exception):
    """The finite replay ran out of raw samples."""


@dataclass(frozen=True)
class Reading:
    tick: int
    depth: int
    streak: str
    value: str
    write_depth: int | None = None
    lag: int | None = None


def span(d):
    return (d-1)//2


class Film:
    """Cache raw samples for replay, not the input queue or transition history."""
    def __init__(self, initial, until, backend="auto", width=64):
        if until < 2 or width < 3:
            raise ValueError("need two ticks and three rays")
        self.until = until
        windows = [w for t in range(until+1)
                   for w in ((t, 0, 1), (t, initial.start+t-width, width))]
        self.backend, samples = sample(initial, windows, backend=backend)
        self.wake = next((t for t, b in enumerate(samples[::2]) if b != samples[0]), None)
        self.rays = [row[::-1] for row in samples[1::2]]

    def depth(self, t, other=None):
        if t > self.until:
            raise Limit
        reference = "0"*len(self.rays[t]) if other is None else self.rays[other]
        for d, (a, b) in enumerate(zip(self.rays[t], reference), 1):
            if a != b:
                return d
        raise Limit

    def streak(self, d, t):
        if t+span(d) > self.until:
            raise Limit
        return "".join(self.rays[u][d-1] for u in range(t, t+span(d)+1))

    def stable(self, d, t):
        return len(set(self.streak(d, t))) == 1

    def hits(self, d, t, count, stop=None):
        while count:
            t += 1
            if stop is not None and t > stop:
                return None
            if self.stable(d, t):
                count -= 1
        return t

    def latest(self, s):
        t, d = 2, self.depth(2)
        while True:
            t = self.hits(d, t, 7, stop=s)
            if t is None:
                return d
            d = self.depth(t)

    def run(self, rules, commands=4):
        table = tuple(pack(w) for w in rules)
        if not table or commands < 1:
            raise ValueError("need a nonempty cyclic table and positive command budget")
        if self.wake is None:
            raise Limit
        s, d = self.wake+4, self.depth(2)
        for i in range(commands):
            raw = self.streak(d, s)
            b = "E" if len(set(raw)) > 1 else ("1" if raw[0] == "0" else "0")
            if b == "E":
                yield Reading(s, d, raw, b)
                return
            k = table[i % len(table)] if b == "1" else 0
            r = s
            if k:
                h = self.latest(s)
                a = next(t for t in range(s-span(h), -1, -1) if self.stable(h, t))
                lag = s-a-span(h)
                yield Reading(s, d, raw, b, h, lag)
                if i+1 == commands:
                    return
                r = self.hits(h, a, 4*k)+span(h)+lag
            else:
                yield Reading(s, d, raw, b)
            if i+1 < commands:
                v = self.hits(d, r, 8)
                s = self.hits(d, v, 8 if b == "1" else 7)
                d = self.depth(v, r)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1")
    parser.add_argument("--rules", default="0", help="comma-separated cyclic appendants")
    parser.add_argument("--ticks", type=int, default=4096)
    parser.add_argument("--commands", type=int, default=4)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    film = Film(install(args.word), args.ticks, args.backend)
    print(film.backend)
    try:
        for item in film.run(args.rules.split(","), args.commands):
            print(item)
    except Limit:
        print("finite sample limit")
