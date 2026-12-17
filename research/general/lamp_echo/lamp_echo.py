"""Track a generated OR register into a second decision of the same orbit.

One optional setting changes exactly one physical site at a named tick.
An empty settings tuple runs the original row throughout. All reported
times are ordinary Rule 30 ticks, and the detector stays at one site.
"""
import argparse
from dataclasses import dataclass

from research.general.lamp_relay.lamp_relay import (
    MARGIN, cells, clocked, require, seed, sensors,
)


END = 4431
TILES = (0x2887, 0x2DC9, 0x247F, 0x3E81, 0x02C3, 0x4665, 0x6BBC)


def width(n):
    """Compute the protected width at the handoff, after shifting the station."""
    if n < 0:
        raise ValueError("negative distance")
    d, stop = 4242+70*n, 28*(76+n)
    edge = d+25-(d+29) % 15
    for t in range(stop):
        require(edge > 938+15*n+t, t, "tile escaped")
        if not TILES[t % 7] >> (edge % 15) & 1:
            edge -= 1
    return edge-(d+21-stop)-13


@dataclass(frozen=True)
class Trace:
    rows: tuple
    low: tuple
    changes: tuple

    def sample(self, t, x=1, length=1):
        return cells(self.rows[t], x, length)

    def launch(self, t, answer):
        """Validate the physical instruction without using a projected word."""
        require(self.sample(t, 1, 2) == 3 and clocked(self.rows[t+1]), t, "clock")
        require(1 - self.sample(t+1, 3)*self.sample(t+1, 4) == answer, t, "NAND")
        require((t in self.low) == (answer == 0), t, "literal word")
        require(self.sample(t+7, 0, 3) == 4*answer, t, "gate")
        require(self.sample(t+8, 1, 2) == 3*answer, t, "register write")
        delay = 8 if answer else 16
        next_starts = [i for i in range(1, delay+1) if clocked(self.rows[t+1+i])]
        require(next_starts == [delay], t, "next instruction")


def run(g, a, b, suffix=1, settings=()):
    """Retain the full past cone for the observed sites and their comparisons."""
    z, o, site = seed(0, g, a, b, suffix, END+MARGIN+1)
    if site != 13 or g not in (14, 15):
        raise ValueError("only the two constant-station families are used")
    settings = dict(settings)
    if any(t not in (4274, 4327) or v not in (0, 1) for t, v in settings.items()):
        raise ValueError("invalid comparison")
    rows, low, changes = [], [], []
    for t in range(END+1):
        if t in settings:
            j = 20 if t == 4274 else 1
            before = z >> (o+site+j) & 1
            if settings[t] != before:
                changes.append((t, j))
                z ^= 1 << (o+site+j)
        word = z >> (o+site-MARGIN) & ((1 << (2*MARGIN+1))-1)
        if sensors(word)[0]:
            low.append(t)
        rows.append(word)
        z ^= (z >> 1) | (z >> 2)
        o -= 1
    return Trace(tuple(rows), tuple(low), tuple(changes))


def echo(b, suffix=1):
    actual = run(14, 1, b, suffix)
    require(actual.sample(4274, 20) == b, 4274, "remote copy")
    expected = (4287, 4343) if b else (4287, 4319, 4351)
    require(tuple(t for t in actual.low if t <= 4359) == expected, 4359, "calendar")
    for s in (0, 1):
        first = run(14, 1, b, suffix, ((4274, s),))
        first.launch(4319, s)
        require(first.sample(4319, 4) == s and first.sample(4320, 5) == 1-s, 4319, "command")
        require(first.sample(4327, 1, 5) == 11*s, 4327, "two copies and data")
        for v in (0, 1):
            second = run(14, 1, b, suffix, ((4274, s), (4327, v)))
            require(second.sample(4327, 1, 5) == 10*s+v, 4327, "single-site comparison")
            require(second.sample(4344, 3, 2) == 3*v, 4344, "second NAND inputs")
            second.launch(4343, 1-v)
            require((4351 in second.low) == (v == 0), 4351, "complement")
            require(second.sample(4359, 1, 3) == 3*v + 4*(s & v), 4359, "joint data")
            require((4359 in second.low) == (v > s), 4359, "comparison")
            require(second.sample(4367, 1, 2) == 3*int(v <= s), 4367, "implication")
            if b == s == v:
                require(actual == second, 4327, "unedited identity")
    return actual


def adder(a, b, suffix=1):
    actual = run(15, a, b, suffix)
    either, total, carry = a | b, a ^ b, a & b
    actual.launch(4319, either)
    require(actual.sample(4327, 1, 5) == 11*either, 4327, "stored OR")
    for v in (0, 1):
        other = run(15, a, b, suffix, ((4327, v),))
        require(other.sample(4327, 1, 5) == 10*either+v, 4327, "stale register copy")
        require(other.sample(4343, 3) == 1-v and other.sample(4343, 5) == 1-v*carry,
                4343, "selected data")
        require(other.sample(4344, 3, 2) == v+2*v*(1-carry), 4344, "selected operands")
        other.launch(4343, 1-v*(1-carry))
        if v == either:
            require(other == actual, 4327, "unedited identity")
    require((4343 in actual.low) == total and (4351 in actual.low) != total,
            4343, "sum and complement")
    require(actual.sample(4359, 1, 2) == 3*total, 4359, "sum copies")
    require(actual.sample(4423, 1, 5) == 3*either+8*total+16*(1-total),
            4423, "carry input")
    require((4423 in actual.low) == carry and actual.sample(4431, 1, 2) == 3*(1-carry),
            4423, "carry")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suffix", type=lambda s: int(s, 0), default=1)
    args = parser.parse_args()
    for b in (0, 1):
        result = echo(b, args.suffix)
        print(f"OR with b={b} gives hits {tuple(t for t in result.low if t <= 4359)}")
    for a, b in ((0, 0), (1, 0), (0, 1), (1, 1)):
        result = adder(a, b, args.suffix)
        print(f"{a}+{b} gives sum {int(4343 in result.low)} and carry {int(4423 in result.low)}")


if __name__ == "__main__":
    main()
