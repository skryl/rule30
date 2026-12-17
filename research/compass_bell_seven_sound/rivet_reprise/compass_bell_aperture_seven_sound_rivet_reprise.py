"""Genuine Siren retries and a replayable three-contact copy sender.

The Siren dates are arithmetic consequences of the launch ranks. The
smaller copy case can run every physical tick from its initial row.
"""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell_seven_sound.rivet_pin.compass_bell_aperture_seven_sound_rivet_pin import (
    Clock, WEST, WORD, first, fit, packed, shift,
)
from research.compass.siren.compass_siren import FLAG, encode, launch, target, trace
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE
from research.watch_head.sentry.watch_head_sentry import tick

SOURCE = Target(Program(("", "010", "")), 0)
COMPILED = target(SOURCE)
PERIOD = 1 << sum(map(len, COMPILED.program.rules))
T = 882
WIDTH = 2199
FUEL = 0x5166584
# Relative to the start of FUEL in physical coordinates, not moving rays.
HEADS = ((0, 20), (98, 113), (882, 882))
TRAIL = (869, 844)
FLIPS = {
    "high": (), "low": (HEADS[0],), "first": (HEADS[1],),
    "second": (HEADS[2],), "erase": (TRAIL,), "twice": (TRAIL, HEADS[2]),
}
# Offset from the comparison wall, ticks after 916 and low-word certificate.
CASES = {
    "high": (0, 3, PACKET), "low": (26, 135, 1116),
    "first": (23, 97, PACKET), "second": (0, 5, 1116),
    "erase": (1, 171, PACKET), "twice": (2, 367, 1116),
}


class Appointment(NamedTuple):
    pop: int
    address: int
    rank_gap: int
    launch: int
    loss: int


def schedule(prefix, k=0, n=0):
    """Compile a geometry without accepting the control bit as an argument."""
    if k < 0 or n < 0:
        raise ValueError("negative ordinal or distance")
    front = "".join("00"+c for c in binary(prefix))
    pop = 12*len(prefix)+29+4*k
    j = 3*pop
    high = launch(0, encode(front+"110"))
    low = launch(0, encode(front+"010"))
    u = launch(j, FLAG[1:]+FLAG*(k+1))-high
    return Appointment(pop, j, high-low, PERIOD*u, first(PERIOD*u, n))


def retries(prefix, k=0, n=0):
    """Check every intervening Siren pop, independently of the layout formula."""
    goal = schedule(prefix, k, n)
    front = "".join("00"+c for c in prefix)
    last = 12*len(prefix)
    result = []
    for on in ("0", "1"):
        data = front+on+"10"
        age = launch(0, encode(data))
        prev = -1
        for row in trace(SOURCE, data, goal.pop):
            t = PERIOD*(launch(3*row.pop, row.tape)-age)
            if t <= prev:
                raise AssertionError("invalid moving clock")
            prev = t
            if on == "0":
                if row.burst or (row.pop >= last and (row.pop-last) % 12 == 0
                                 and row.tape != encode("010")):
                    raise AssertionError("ordinary branch")
                continue
            if row.pop == last+12 and row.tape != FLAG+encode("010"):
                raise AssertionError("first flag")
            if row.pop == last+16 and row.tape != encode("010")+FLAG*2:
                raise AssertionError("first offspring")
            if row.pop >= last+28 and (row.pop-last) % 4 == 0:
                copies = (row.pop-last-28)//4+2
                if row.tape != FLAG*copies:
                    raise AssertionError("broken train")
            if row.tape.startswith("11") and row.pop % 4 == 1:
                result.append((row.pop, t, t % 13))
    if len(result) != k+2 or result[-1][:2] != (goal.pop, goal.launch):
        raise AssertionError("launch versus schedule")
    return result


def walk(z, count):
    for _ in range(count):
        z = shift(z)
    return z


@lru_cache(maxsize=1)
def reference():
    """Reconstruct the common 2,226 bits including the bare clock word."""
    width = WIDTH-64
    v = int("".join(str(COLUMNS[i % 533] >> 6 & 1) for i in range(width-1)), 2)
    panel = fit(v, width, WORD, 32) | WORD << width
    return fit(panel, WIDTH, FUEL, T) | FUEL << WIDTH


def strip(mode, upto=916):
    """Exact upper half-row. Its origin shifts right by one per tick."""
    if mode not in FLIPS or upto < 0:
        raise ValueError("invalid history or tick")
    z = reference()
    last = 0
    for t, dx in FLIPS[mode]:
        if t > upto:
            break
        z = walk(z, t-last) ^ 1 << (WIDTH+dx-t)
        last = t
    return walk(z, upto-last)


def verify(mode):
    """Independent packet or lock check on the intact western field."""
    k, wait, expect = CASES[mode]
    width = 2132-41*k
    z = strip(mode)
    if any((z >> i & 1) != (COLUMNS[(2131-i) % 533] >> 8 & 1)
           for i in range(width)):
        raise AssertionError("broken field")
    z >>= width
    for t in range(wait):
        c = CLOCK >> ((8+k+t) % 13) & 1
        if not c and z & 1:
            raise AssertionError("early 01")
        z = tick(z, c)
    phase = (8+k+wait) % 13
    if expect == PACKET:
        if phase != 11 or z & 65535 != PACKET:
            raise AssertionError("absent packet")
        return 916+wait+129*(981-k)+1
    if phase or z & 2047 != expect or expect not in SAFE:
        raise AssertionError("absent lock")
    return None


@lru_cache(maxsize=1)
def common():
    """Fit the entire common strip once, with no data argument."""
    width = 40*916
    v = int("".join(str(COLUMNS[i % 533] >> 8 & 1) for i in range(width)), 2)
    return fit(v, width, reference(), 916) | reference() << width


def board(bit=1, n=0):
    if bit not in (0, 1) or n < 0:
        raise ValueError("invalid bit or distance")
    z = common() ^ ((1-bit) << (40*916+WIDTH+20))
    return Row(f"{z:038866b}"[::-1], 534+533*n, WEST, "0")


def replay(mode, n=0, through=None):
    """Observe the fixed station every tick. Edits are separate diagnostics."""
    if through is None:
        through = 127560+1677*n
    if mode not in FLIPS or through < T:
        raise ValueError("include the second generated command")
    data = board(int(mode != "low"), n)
    lo = -11-through
    root = 39373+533*n
    flips = {} if mode == "low" else dict(FLIPS[mode])
    x = packed(data, lo, root+27+through-lo)
    samples = dict(HEADS+(TRAIL,))
    taps = []
    monitor = Clock()
    for t in range(through+1):
        if t in flips:
            x ^= 1 << (root+flips[t]-lo)
        if t in samples:
            taps.append(x >> (root+samples[t]-lo) & 1)
        monitor.step(t, x >> (-11-lo))
        x = (x << 1) ^ (x | x >> 1)
    return tuple(taps), monitor.result()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", default="")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--raw", choices=tuple(FLIPS)+("all",))
    args = parser.parse_args()
    if not args.raw:
        print("Siren rank plan", schedule(args.prefix, args.ordinal, args.distance))
        for pop, t, phase in retries(args.prefix, args.ordinal, args.distance):
            print("pop", pop, "launch", t, "phase", phase)
    for mode in FLIPS:
        if args.raw not in (None, mode, "all"):
            continue
        expected = verify(mode)
        if expected is not None:
            expected += 1677*args.distance
        print(mode, "first loss", expected)
        if args.raw:
            samples, clock = replay(mode, args.distance)
            print("at ticks 0, 98, 869, 882", samples, "first 0010", clock.horizontal)
            if clock.horizontal != expected:
                raise AssertionError("stationary observation")


if __name__ == "__main__":
    main()
