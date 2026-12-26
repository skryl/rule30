"""A population test changes the source of a product in an evolving panel."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.coupler.stripe_select import (
    coupler_stripe_select_bank_vote_east_ruler_program_drive_return_selector as selector,
)
from research.general.lamp_stop import carrier29_rim_duet_checker as checker
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Panel(NamedTuple):
    g: int
    z: int
    u: int
    v: int
    w: int

    def visit(self):
        g, z, u, v, w = self
        key = z ^ g
        source = v ^ (g & u)
        return (
            (0, 35, key), (193, 37, source),
            (277, 38, w ^ (u if g & z else v)),
            (651, 36, u ^ key), (651, 37, v ^ (1-key)),
            (987, 38, w ^ (u if key else v)),
        )

    def step(self):
        g, z, u, v, w = self
        return Panel(1-g, z ^ g, u ^ z ^ g, v ^ 1 ^ g ^ z ^ ((1-g) & u),
                     w ^ 1 ^ ((1-z) & (v ^ (g & u))))

    def patch(self):
        if any(k not in (0, 1) for k in self):
            raise ValueError("panel requires five bits")
        x = selector.panel(0, 0, 0, 1, 0, self.g, self.z)
        y = Row(f"{self.w}{self.v}{self.u}"+x.data, -38)
        return "".join(str(y[i] ^ (y[i+1] | y[i+2])) for i in range(-40, -1))


EXAMPLE = Panel(1, 1, 1, 1, 0)


def cycles(n):
    return 266+12383*((n+1001)//1024)


def pad(bits):
    n = len(binary(bits))
    return bits+"0"*(22+1024*((n+1001)//1024)-n)


def board(bits, initial):
    x = checker.board(pad(bits), 0, 0)
    return Row(initial.patch()+x.data[2:], -2059, "0", x.right)


def replay(bits, initial=EXAMPLE, backend="auto"):
    x = board(bits, initial)
    m = cycles(len(bits))
    windows, expected = [], []
    r = initial
    for i in range(m+1):
        for d, offset, value in r.visit():
            t = 8192*i+d
            windows.append((t, t-offset-2019, 1))
            expected.append(str(value))
        if i < m:
            r = r.step()
    t = 8192*m+1797
    windows.extend(((t, t-2057, 4), (t+1, t+1-2057, 1)))
    engine, raw = sample(x, windows, backend)
    if raw[:-2] != expected:
        raise AssertionError("earlier visit changed")
    z = int("1" not in bits)
    a = r.v ^ (r.g & (r.z if z else r.u))
    b = r.u ^ r.g ^ ((1-z) & (1-r.z))
    c = r.z ^ (z & (1-r.g))
    if raw[-2][1:] != f"{a}{b}{c}" or int(raw[-1]) != (int(raw[-2][0]) ^ (a | b)):
        raise AssertionError((r, z, raw[-2:]))
    if initial == EXAMPLE and m % 8 == 2 and raw[-2][1]+raw[-1] != str(1-z)*2:
        raise AssertionError("incorrect consecutive outputs")
    return engine, len(windows), r, raw[-2:]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=["auto", "avx2", "avx512"], default="auto")
    args = parser.parse_args()
    for s in (EXAMPLE, Panel(1, 0, 0, 0, 0), Panel(1, 0, 0, 1, 0)):
        for high in "01":
            print(s, high, replay(high+"0"*21, s, args.backend), flush=True)
