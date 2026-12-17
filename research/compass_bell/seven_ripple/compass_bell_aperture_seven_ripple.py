"""Diagnostic copies of Twist. A star means one edit on the identity word."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell.seven_twist.compass_bell_aperture_seven_twist import TABLE, blocks, encode, read_time
from research.general.orbits.orbits import cone, first
from research.general.rule30.rule30 import Row


class Report(NamedTuple):
    states: str
    probes: tuple[tuple[int, int, int, int], ...]
    first: int | None
    last_tick: int


def installed(commands):
    return commands.replace("*", "I")


def probe(m, i):
    return 84+280*i, 15*(blocks(m)-5*i)-1


def replay(commands, gate="I", backend="auto"):
    """Apply only the explicitly marked diagnostic changes, after testing 01."""
    m = len(commands)
    row = encode(installed(commands), gate, backend)
    end = read_time(m)+64
    x = int(cone(row, -end, end+2)[::-1], 2)
    t = 0

    def until(stop):
        nonlocal x, t
        while t < stop:
            if (x >> end) & 3 == 2:
                raise AssertionError(("premature report", t))
            x = (x << 1) ^ (x | (x >> 1))
            t += 1

    states = "0"
    probes = []
    until(56)
    for i, g in enumerate(commands):
        b = int(states[-1])
        if g in "I*":
            tick, j = probe(m, i)
            until(tick)
            if (x >> (j+end)) & 1 != b:
                raise AssertionError(("generated bit", i, b))
            if g == "*":
                x ^= 1 << (j+end)
            b1 = b ^ (g == "*")
            probes.append((tick, j, 27+15*b, 27+15*b1))
        else:
            b1 = int(TABLE[g][b])
        until(56+280*(i+1))
        k = 15*(blocks(m)-5*(i+1))+3
        if (x >> (k+end)) & 1 != b1:
            raise AssertionError(("next state", i, b1))
        states += str(b1)
    # The remaining alarm cone is exact through 'end' for either exterior.
    bits = f"{x:0{2*end+2}b}"[::-1][t:2*end+2-t]
    _, hit = first(Row(bits, t-end, "0", "0"), "01", end-t, backend)
    if hit is not None:
        hit += t
    expected = read_time(m)+6 if TABLE[gate][int(states[-1])] == "1" else None
    if hit != expected:
        raise AssertionError((commands, gate, states, hit, expected))
    return Report(states, tuple(probes), hit, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="?", default="*I*")
    parser.add_argument("--gate", choices=TABLE, default="I")
    args = parser.parse_args()
    print(replay(args.commands, args.gate))
