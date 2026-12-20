"""Replay the four-contact register and the fixed 17-cell alarm on real Rule 30."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_path import WORDS, plate


REST = "001"
PINS = (345, 347, 348)
CONTACTS = (0, 6, 22, 31)
STATION = -1758


@cache
def tails():
    west = "".join(plate(1, (37+13*k) % 34)[::-1] for k in range(34))
    east = "".join(plate(1, (11+21*k) % 34) for k in range(34))
    return west, east


def install(bits):
    """Load A, B, S directly at rays 345, 347, 348."""
    if len(binary(bits)) != 3:
        raise ValueError("supply exactly three bits in A,B,S order")
    data = list(plate(0, 24))
    for i, d in zip(PINS, bits, strict=True):
        data[i] = d
    return Row("".join(data), 0, *tails())


def orbit(bits, cycles=1, backend="auto"):
    if cycles < 0:
        raise ValueError("negative cycle count")
    times = [34*k+r for k in range(cycles) for r in CONTACTS] + [34*cycles]
    engine, raw = sample(install(bits), [(t, t+345, 4) for t in times], backend)
    return engine, [(t, v[0]+v[2:]) for t, v in zip(times, raw, strict=True)]


def watch(bits, backend="auto", *, change_after=None):
    """Watch both possible alarm words at one station without sampling the register.

    Passing change_after=n explicitly requests a diagnostic run. It starts
    at REST, then assigns A, B, S after 18*n complete 34-tick cycles.
    """
    x = install(bits)
    flips = []
    through = 6081
    if change_after is not None:
        if change_after < 0:
            raise ValueError("negative delay")
        x = install(REST)
        t = 612*change_after
        through += 2388*change_after
        flips = [(t, t+j) for j, a, b in zip(PINS, REST, bits, strict=True) if a != b]
    hits = []
    for word in WORDS:
        engine, tick = first(x, word, through, backend, site=STATION, flips=flips)
        if tick is not None:
            hits.append((tick, word[0]))
    return engine, min(hits, default=None)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", help="three bits in A,B,S order")
    p.add_argument("--cycles", type=int, default=2)
    p.add_argument("--diagnostic", type=int, help="also try a late assignment at tick 612*n")
    args = p.parse_args()
    engine, contacts = orbit(args.bits, args.cycles)
    print(engine, "contacts", contacts)
    print("first marker at", STATION, watch(args.bits)[1])
    if args.diagnostic is not None:
        print("diagnostic only", watch(args.bits, change_after=args.diagnostic)[1])
