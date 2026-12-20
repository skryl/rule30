"""Fold an actual Rule 30 pulse count by two, then branch on the remainder.

The rotation uses a single unsigned input site if the run starts one tick
into the fixed preparation. The four fixed generators use separate panels.
Their composition acts on six states. They are not six-bit registers.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow import (
    HEAD, PROJECT, TILES, TICKS, WIDTH, instruction, record, tiles,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic_flow_aligned import (
    Q, _advance, decode, pair_samples, unscan,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

ACTIVE = 0x3166D311A134103C87A
HISTORY = ("000021222020012120202021221201220122012212120021212212012202"
           "01220212121200212200121")
COMMANDS = ("right", "flip", "mix", "merge")
OFFSETS = ((0, 3, 0, 3), (3, 0, 3, 0), (3, 0, 1, 2), (3, 0, 1, 1))
TRANSITIONS = ("031425", "304152", "302154", "302153")
PIN = 1571


def entrance(i: int) -> str:
    if i not in range(6):
        raise ValueError("expected a count in 0..5")
    return _advance(f"{HEAD[0]:016b}"[::-1] + tiles("0"*(4*i)), 24*i)


def convert(post: str) -> str:
    """Invert the common boundary through the following passive panels."""
    prior, active = unscan(Q*5, f"{ACTIVE:082b}"[::-1])
    _, suffix = unscan(prior + HISTORY, tiles("0"*11) + post + TILES[0][:11])
    return tiles("100010") + active + suffix


@lru_cache(maxsize=4)
def rotate_body(width: int, bit: int = 0) -> str:
    if width not in (2, 3) or bit not in (0, 1):
        raise ValueError("expected width 2 or 3 plus one bit")
    body = convert(tiles(PROJECT[5]) + instruction("1221", "0110", bit)
                   + instruction("1221", "0110")*(width-2)
                   + instruction("1221", "0000"))
    if len(body) != 586 + WIDTH*width + 11:
        raise ValueError("incorrect rotation width")
    return body


def seed(i: int, bit: int, width: int = 3) -> Row:
    """No host arithmetic on the rotation input bit beyond setting one site."""
    if bit not in (0, 1) or not 0 <= i < 2*width:
        raise ValueError("invalid rotation input")
    first = entrance(i)
    bits = list(_advance(first + rotate_body(width), 1))
    bits[len(first)+PIN] = str(bit)
    return Row("".join(reversed(bits)), 1-len(bits))


@lru_cache(maxsize=4)
def generator_body(cmd: str) -> str:
    """Each add/hold table acts on the two live bits after their spin."""
    f = OFFSETS[COMMANDS.index(cmd)]
    panels = []
    for step in range(3):
        key = "".join("2" if step < amount else "1" for amount in f)
        panels.append(record("R" + key, fields=TILES[:2]))
        f = tuple(f[j] for j in (2, 0, 3, 1))
    body = convert("".join(panels) + tiles(PROJECT[0]))
    if len(body) != 6148 + 11:
        raise ValueError("incorrect generator width")
    return body


def generator_seed(i: int, cmd: str) -> Row:
    bits = entrance(i) + generator_body(cmd)
    return Row(bits[::-1], 1-len(bits))


def observe(row: Row, i: int, cuts, backend):
    """The last probe is a raw zero output. Pair scans are diagnostics."""
    rays = 16 + 56*i
    groups = [list(pair_samples(t, rays+r, bound=5)) for t, r in cuts]
    t, r = cuts[-1]
    zero = t+15, t+15-rays-r-10, 1
    probes = sorted([p for group in groups for p in group] + [zero])
    engine, values = sample(row, probes, backend)
    cells = dict(zip(probes, values, strict=True))
    states = [decode(cells[p] for p in group) for group in groups]
    return engine, states, int(cells[zero])


def read(row: Row, i: int, width: int = 3, *, backend="auto"):
    cuts = [(406+j*TICKS, 586+j*WIDTH) for j in range(width+1)]
    return observe(row, i, cuts, backend)


def read_generator(row: Row, i: int, *, backend="auto"):
    engine, states, zero = observe(row, i, [(4043, 6148)], backend)
    return engine, states[0], zero


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    for i in range(6):
        for bit in (0, 1):
            row = seed(i, bit)
            engine, states, zero = read(row, i, backend=args.backend)
            expected = i//2 + 3*((i % 2) ^ bit)
            assert states[0] == (i//2, i % 2)
            assert states[-1] == (expected, 0) and zero == int(expected == 0)
            print(f"{engine}  count {i}  pin {bit}  states {states}  raw zero {zero}")
    for cmd, goal in zip(COMMANDS, TRANSITIONS, strict=True):
        found = ""
        for i in range(6):
            row = generator_seed(i, cmd)
            engine, (count, marker), zero = read_generator(row, i, backend=args.backend)
            assert not marker and zero == int(count == 0)
            found += str(count)
        assert found == goal
        print(f"{engine}  {cmd:5}  012345 → {found}")


if __name__ == "__main__":
    main()
