"""A five-site recurring detector on a period-28 Rule 30 carrier.

A direct launch changes site 14 + 7n. The paired mode uses adjacent
independent switches and produces a physical NAND at tick eleven.
The same clock-free detector reads both modes.
"""
import argparse
from itertools import product

from research.general.rule30.rule30 import Row, binary

PATTERN = 0x62D93F
PERIOD = "".join(str((PATTERN >> i) & 1) for i in range(28))
SITES = (0, 1, 3, 8, 9)
MASK = sum(1 << i for i in SITES)
QUIET = {2, 8, 259, 267, 521, 523, 768, 769, 770}


def background(i, t=0):
    """The unperturbed space-time diagram at any integer position."""
    return (PATTERN >> ((i - 6 * t) % 28)) & 1


def load(bits, suffix=None):
    """Switch any subset of the eligible cells in the initial row."""
    binary(bits)
    if suffix is not None:
        binary(suffix)
        if "1" not in bits:
            raise ValueError("a free suffix requires a launch")
        bits = bits[: bits.index("1") + 1]
    length = 14 + 7 * (len(bits) - 1) + 1
    data = [background(i) for i in range(length)]
    for n, bit in enumerate(bits):
        data[14 + 7 * n] ^= int(bit)
    if suffix is not None:
        data.extend(map(int, suffix))
    shift = len(data) % 28
    return Row("".join(map(str, data)), 0, PERIOD[::-1], PERIOD[shift:] + PERIOD[:shift])


def switches(bits, suffix=None):
    """Two switches per block. A 1 lowers the carrier site to zero."""
    binary(bits)
    if len(bits) % 2:
        raise ValueError("each block requires two switch bits")
    if suffix is not None:
        binary(suffix)
        if "1" not in bits:
            raise ValueError("a free suffix requires an active block")
    length = 28 * (len(bits) // 2) + 15
    data = [background(i) for i in range(length)]
    for i, bit in enumerate(bits):
        data[32 + 28 * (i // 2) + i % 2] ^= int(bit)
    if suffix is not None:
        data.extend(map(int, suffix))
    shift = len(data) % 28
    return Row("".join(map(str, data)), 0, PERIOD[::-1], PERIOD[shift:] + PERIOD[:shift])


def generated(row, block=0):
    """Read the physical NAND at tick 11 without inspecting the switches."""
    if block < 0:
        raise ValueError("negative block")
    site = 24 + 28 * block
    return list(row.cone(site, site, 11))[-1][0]


def replay(row, ticks, flip_block=None):
    """Simulate the backward cone of sites 0..9 with one optional flip.

    The diagnostic inverts the computed cell at exactly tick 11.
    If the given block lies outside the cone the edit has no effect.
    """
    if ticks < 0 or (flip_block is not None and flip_block < 0):
        raise ValueError("negative horizon or block")
    x = sum(row[i] << (i + ticks) for i in range(-ticks, ticks + 10))
    reports = []
    for t in range(ticks + 1):
        pad = ticks - t
        if t == 11 and flip_block is not None:
            site = 24 + 28 * flip_block
            if site <= 9 + pad:
                x ^= 1 << (pad + site)
        if ((x >> pad) & MASK) not in QUIET:
            reports.append(t)
        x ^= (x >> 1) | (x >> 2)
    return reports


def alarm(window):
    """Only five cells of the contemporaneous ten-cell span are read."""
    return sum(window[i] << i for i in SITES) not in QUIET


def hits(row, ticks):
    """Exact finite light-cone replay. No periodic boundary at the crop."""
    return [t for t, w in enumerate(row.cone(0, 9, ticks)) if alarm(w)]


def ring(t):
    """The ten-cell window at phase t on the quiet trajectory."""
    return sum(background(i, t) << i for i in range(10))


def successors(x):
    """All possible windows one tick later, allowing both exterior bits."""
    for a, b in product((0, 1), repeat=2):
        u = x + 1024 * b
        yield ((a + 2 * u) ^ (u | (u >> 1))) % 1024


def certificate():
    """Regenerate the rank and phase bytes checked in PostGlintRank."""
    core = {x for x in range(1024) if x & MASK in QUIET}
    dist = [0] * 1024
    sizes = []
    while True:
        sizes.append(len(core))
        edges = {x: set(successors(x)) & core for x in core}
        incoming = set().union(*edges.values())
        new = {x for x in incoming if edges[x]}
        if new == core:
            break
        for x in core - new:
            dist[x] = len(sizes) + 16 * (x in incoming)
        core = new
    assert sizes[-1] == 14 and len(sizes) == 11
    loop = [ring(t) for t in range(14)]
    assert set(loop) == core
    for t, x in enumerate(loop):
        assert edges[x] == {loop[(t + 1) % 14]}
        dist[x] = 11 + 16 * t
    table = sum(a << (8 * j) for j, a in enumerate(dist))
    phases = sum(x << (10 * j) for j, x in enumerate(loop))
    return sizes, table, phases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0011")
    parser.add_argument("--pairs", action="store_true", help="use a pair of switches per block")
    parser.add_argument("--flip-block", type=int, help="invert the live NAND, counting from 0")
    parser.add_argument("--suffix")
    parser.add_argument("--ticks", type=int, default=300)
    parser.add_argument("--certificate", action="store_true")
    args = parser.parse_args()
    if args.certificate:
        sizes, table, phases = certificate()
        print("remaining", sizes)
        print("rank", hex(table))
        print("loop", hex(phases))
        return
    if args.flip_block is not None and not args.pairs:
        parser.error("--flip-block is for --pairs")
    row = (switches if args.pairs else load)(args.bits, args.suffix)
    if args.pairs:
        print("tick 11", [generated(row, i) for i in range(len(args.bits) // 2)])
    reports = replay(row, args.ticks, args.flip_block)
    print("first", reports[0] if reports else None)
    print("count", len(reports))
    print("first 20", reports[:20])


if __name__ == "__main__":
    main()
