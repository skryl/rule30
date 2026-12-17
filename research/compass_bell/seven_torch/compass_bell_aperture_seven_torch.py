"""Autonomous Rule 30 command delivery on the period-15 ether."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell.seven_anchor.compass_bell_aperture_seven_anchor import initial
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD, line
from research.compass_bell.seven_rotor.compass_bell_aperture_seven_rotor import PROGRAMS
from research.general.orbits.orbits import first, rewind, sample
from research.general.rule30.rule30 import Row


class Report(NamedTuple):
    phases: tuple[tuple[int, int], ...]
    first: int | None
    last_tick: int


def blocks(m):
    return 170*(m+1)+3


def read_time(m, k):
    if k not in range(m+2):
        raise ValueError("expected 0 <= k <= length+1")
    return 70*blocks(m)-5-84*k


@lru_cache(maxsize=16)
def controller(m, k, gate, backend="auto"):
    """The left half has access only to the length, target and selector."""
    if gate not in (0, 2, 4, 6):
        raise ValueError("expected gate 0, 2, 4 or 6")
    t = read_time(m, k)
    drive = ("0111111"*((t+6)//7))[:t]+f"{PROGRAMS[gate]:041b}"[::-1]+"0"
    return rewind(drive, "10", 6*len(drive), backend)


@lru_cache(maxsize=32)
def stream(bits):
    """Two inverse operations on the bare ether. No target or selector."""
    if set(bits)-{"0", "1"}:
        raise ValueError("expected a binary command string")
    n = blocks(len(bits))
    extent = 15*(n+3)
    walls = [bytes(line(d, i % 15) for i in range(extent+1)) for d in range(7)]
    x = bytearray(walls[0])
    r = 168*(len(bits)+1)+3
    for c in reversed("0"+bits):
        bound = 15*r-12
        for d in reversed(range(56 if c == "1" else 140)):
            prev = bytearray(walls[d % 7])
            a, b = prev[bound], prev[bound+1]
            for i in range(bound, 1, -1):
                a, b = x[i] ^ (a | b), a
                prev[i-1] = a
            x = prev
            bound -= 1
        if c == "1":
            x[15*r+18] ^= 1
        r += 2
    for i in range(38):
        x[15*n+1+i] = (0x77c657c1 >> i) & 1
    return bytes(48+b for b in x[1:]).decode()


def encode(bits, k, gate=4, backend="auto"):
    left = controller(len(bits), k, gate, backend)
    return Row(left+stream(bits), 1-len(left), "10", PERIOD)


def source(bits, k, gate=4, backend="auto"):
    """Initial clock and data for the fixed binary cyclic tag program."""
    m = len(bits)
    return initial(encode(bits, k, gate, backend), 6*(read_time(m, k)+42), blocks(m)+3)


def replay(bits, k, gate=4, backend="auto"):
    row = encode(bits, k, gate, backend)
    m = len(bits)
    n = blocks(m)
    t, j = 140, 15*(n-4)+18
    queries = []
    for bit in bits:
        queries.extend(((t, j, 1), (t+55, j-17, 2)))
        j -= 30
        t += 56 if bit == "1" else 140
    controls = []
    if queries:
        _, words = sample(row, queries, backend)
        for bit, cmd, pair in zip(bits, words[::2], words[1::2]):
            if (cmd, pair) != (("0", "00") if bit == "1" else ("1", "01")):
                raise AssertionError(("command or veto", bit, cmd, pair))
            controls.append((27+15*int(cmd), 375+15*int(pair[1])))
    end = read_time(m, k)+96
    _, hit = first(row, "01", end, backend)
    ones = bits.count("1")
    if ones > k:
        expected = 70*n-84*ones
    else:
        yes = gate & (2 if ones == k else 4)
        expected = read_time(m, k)+41 if yes else None
    if hit != expected:
        raise AssertionError((bits, k, gate, hit, expected))
    return Report(tuple(controls), hit, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="101")
    parser.add_argument("--k", type=int, default=2)
    parser.add_argument("--gate", type=int, default=4)
    args = parser.parse_args()
    print(replay(args.bits, args.k, args.gate))
