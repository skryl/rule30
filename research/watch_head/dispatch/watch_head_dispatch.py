"""A stationary command arrival followed by recurring Rule 30 selectors."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.ray.watch_ray import wire


BED = f"{175055832:029b}"[::-1]


def board(size):
    """Outward bits of the selector controller."""
    return ("1" + BED * ((size + 28) // 29))[:size]


@lru_cache(maxsize=8)
def arm(ticks):
    """Initial left rail, shared by all operands and command blocks."""
    bits = tuple(map(int, board(1 + 22*ticks)))
    return "".join(map(str, wire([(0, 0)] * ticks, bits)))


def turn(x):
    """Five pulse updates, extending the word by six bits in total."""
    def pulse(w):
        return ((w << 1) | 1) ^ (w | w >> 1)
    x = (pulse(x) << 1) | 1
    for _ in range(4):
        x = pulse(x)
    return x


def choose(triple):
    a, b, c = triple
    return 1 - (a if b else c)


def signal(s):
    return s[:6] == "110001" and "1" in s[7:10]


@dataclass(frozen=True)
class Input:
    delay: int
    near: int
    route: int
    invert: int
    far: int
    extra: int = 0

    def __post_init__(self):
        if self.delay < 1 or self.extra < 0:
            raise ValueError("positive delay and nonnegative extra word required")
        if {self.near, self.route, self.invert, self.far} - {0, 1}:
            raise ValueError("the operands and command fields must be bits")

    @property
    def ticks(self):
        return 8*self.delay

    @property
    def command(self):
        return self.route | self.invert << 1 | self.far << 2 | 8 | self.extra << 4

    @property
    def row(self):
        t = self.ticks
        left = arm(t)[::-1]
        gap = str(int(self.near)) + "0" * (2*t - 1)
        return Row(left + gap + f"{self.command:b}"[::-1], -t-len(left), BED)

    @property
    def output(self):
        if self.route:
            return self.near
        return 1 - (self.near if self.invert else self.far)

    def words(self, rounds):
        """Predict the word independently, following the left-moving command."""
        z = self.command
        for _ in range(self.ticks):
            z = (z << 2) ^ (z << 1 | z)
        z ^= self.near
        for _ in range(rounds + 1):
            yield z
            z = turn(z)


def replay(p, rounds=12, backend="auto"):
    """Check first stationary hit, left controller and every register bit."""
    if rounds < 1:
        raise ValueError("need at least one selector round")
    t = p.ticks
    windows = [(i, -6, 10) for i in range(t + 1)]
    width = p.command.bit_length() + 2*t
    # A whole period, the exceptional first bit, and one further period.
    head = board(1 + 2*len(BED))[::-1]
    windows.extend((t+5*n, -n-len(head), len(head)+width+6*n+2)
                   for n in range(rounds + 1))
    backend, samples = sample(p.row, windows, backend)
    hit = next((i for i, s in enumerate(samples[:t+1]) if signal(s)), None)
    if hit != t:
        raise AssertionError(("stationary hit", hit, t))
    triples = []
    for n, (w, data) in enumerate(zip(p.words(rounds), samples[t+1:], strict=True)):
        field = data[len(head):]
        if (not data.startswith(head) or w.bit_length() != width+6*n or
                int(field[::-1], 2) != w):
            raise AssertionError(("full row", n))
        triple = tuple(map(int, field[:3]))
        if n and triple[0] != choose(triples[-1]):
            raise AssertionError(("selector", n))
        if n >= 2 and triple[1] == triple[0]:
            raise AssertionError(("branch", n))
        triples.append(triple)
    if triples[1][0] != p.output:
        raise AssertionError("wrong command result")
    return backend, triples


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("delay", type=int)
    parser.add_argument("near", type=int)
    parser.add_argument("route", type=int)
    parser.add_argument("invert", type=int)
    parser.add_argument("far", type=int)
    parser.add_argument("--extra", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    p = Input(args.delay, args.near, args.route, args.invert, args.far, args.extra)
    backend, rows = replay(p, args.rounds, args.backend)
    print(f"{backend}, first signal at tick {p.ticks} on sites -6..3")
    print("tick  site   record  selector  alternate  result")
    for n, (a, b, c) in enumerate(rows[:-1]):
        print(f"{p.ticks+5*n:4d}  {-n:4d}      {a}         {b}          {c}         {rows[n+1][0]}")


if __name__ == "__main__":
    main()
