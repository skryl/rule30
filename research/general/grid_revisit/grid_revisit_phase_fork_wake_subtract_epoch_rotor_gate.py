"""A moving underflow word controlled by the live zero of a three-bit register."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch_rotor as rotor
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import tick

PORT = rotor.route.J
MARKER = f"{0x1D1:012b}"[::-1]


def seed(v):
    if v not in range(16):
        raise ValueError("expected a four-bit value")
    spare = (0xA, 0, 0, 6, 6, 6, 2, 8)
    return 16*rotor.seed(v % 8)+spare[v % 8]+v//8


@cache
def east():
    """Advance one fixed periodic eastern stock to phase 25."""
    row = rotor.loop.install(None, 0, 0)
    cut = row.start+len(row.data)
    n = cut-PORT+len(row.right)
    x = int(cone(row, PORT, PORT+n+68)[::-1], 2)
    for _ in range(34):
        x = tick(x)
    word = f"{x & ((1 << n)-1):0{n}b}"[::-1]
    return word[:cut-PORT], word[cut-PORT:]


def install(v, *, asleep=False):
    """The initial mode is a single raw bit for either value 4 or 12."""
    if asleep and v not in (4, 12):
        raise ValueError("the hold mode starts with 4 or 12")
    patch, periodic = east()
    initial = seed(v) ^ (int(asleep) << 13)
    return Row(f"{initial:022b}"[::-1]+patch, PORT-22, right=periodic)


@dataclass(frozen=True)
class Turn:
    tick: int
    word: str
    flag: int
    following_high: int

    @property
    def high(self):
        return int(self.word[0])

    @property
    def low(self):
        return rotor.value(int(self.word[4:][::-1], 2))


@dataclass(frozen=True)
class Report:
    engine: str
    turns: tuple[Turn, ...]
    hits: tuple[int, ...]


def replay(v, turns=18, *, asleep=False, enable=None, suppress=None, backend="auto"):
    """Watch every tick on the same rays and optionally intervene at one site.

    enable=m raises the run pin at the start of a sleeping turn.
    suppress=m clears the live equality flag at a four-bit underflow.
    Each diagnostic occurs immediately after the specified sample.
    """
    if turns <= 0:
        raise ValueError("at least one turn required")
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast to replay the complete orbit")
    if enable is not None and (not asleep or not 0 <= enable < turns):
        raise ValueError("enable needs an observed sleeping turn")
    if suppress is not None and (asleep or not 0 <= suppress < turns or suppress % 16 != v):
        raise ValueError("suppress needs a four-bit underflow on an active run")

    row = install(v, asleep=asleep)
    flip = None
    if enable is not None:
        t = 272*enable
        flip = (t, PORT-9+t)
    if suppress is not None:
        t = 272*suppress+148
        flip = (t, PORT-21+t)
    probes = [(t, PORT-22+t, 22 if t % 272 == 0 else 12) for t in range(272*turns+1)]
    engine, raw = sample(row, probes, backend, flip=flip)
    hits = tuple(t for t, word in enumerate(raw) if word.startswith(MARKER))
    steps = tuple(Turn(t, raw[t], int(raw[t+148][1]), int(raw[t+272][0]))
                  for t in range(0, 272*turns, 272))
    return Report(engine, steps, hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int, choices=range(16))
    parser.add_argument("--turns", type=int, default=18)
    parser.add_argument("--asleep", action="store_true", help="start on the silent two-turn loop")
    diagnostic = parser.add_mutually_exclusive_group()
    diagnostic.add_argument("--enable", type=int, metavar="TURN")
    diagnostic.add_argument("--suppress", type=int, metavar="TURN")
    args = parser.parse_args()
    result = replay(args.value, args.turns, asleep=args.asleep, enable=args.enable,
                    suppress=args.suppress)
    print(result.engine, "marker", MARKER, "ticks", result.hits)
    print("tick  H  low  E  next H")
    for turn in result.turns:
        print(f"{turn.tick:4}  {turn.high}   {turn.low}   {turn.flag}    {turn.following_high}")
