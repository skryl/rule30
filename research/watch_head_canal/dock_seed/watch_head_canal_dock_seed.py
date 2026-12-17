"""Two generations on one ordinary Rule 30 orbit at native launch ages."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import re

from research.compass_queue.overview.compass_queue import body, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, SAFE, tick, verify_safe
from research.watch_head_canal.dock.watch_head_canal_dock import DETECTOR, walk


PROGRAM = Program(("1", ""))
TERMINAL = 6415
LEFT = -6479


@lru_cache(None)
def seed():
    """The common row through its upper 6410 sites."""
    path = REPO_ROOT.joinpath("Rule30")/"WatchHeadCanalDockSeedWord.lean"
    match = re.search(r"^def seed : Nat := (0x[0-9a-f]+)$", path.read_text(), re.MULTILINE)
    if match is None:
        raise AssertionError("missing seed")
    return int(match.group(1), 16)


@lru_cache(None)
def extended(margin=1024):
    """Extra western cells for animation of the full detector neighborhood.

    Tick 6415 is the exact Dock terminal with the phase-four medium
    through site zero. Invert a longer interval of that same row.
    """
    from research.watch_head_canal.direct.watch_head_canal_direct import undo
    if margin < 0:
        raise ValueError("negative margin")
    medium = sum((COLUMNS[(64+margin-i) % 533] >> 4 & 1) << i for i in range(margin))
    terminal = (walk(seed(), TERMINAL) << margin) | medium
    raw = undo(terminal, TERMINAL)
    if raw >> margin != seed() or walk(raw, TERMINAL) != terminal:
        raise AssertionError("wrong extended seed")
    return raw


def preview(word):
    """Exact finite cone through each example's final displayed tick."""
    if len(word) > 2 and word not in ("000", "001"):
        raise ValueError("unsupported preview")
    age, site = placement(word)
    return Row(f"{walk(extended(), age):b}"[::-1], LEFT-1024+age-site)


def placement(word):
    """Absolute tick and site on the common orbit, from the raw tape."""
    age = 2*launch(0, binary(word))
    site = 16*body(word[1:])+12*8**len(word)*int(word.startswith("1"))-64
    return age, site


@lru_cache(None)
def closure():
    verify_safe()
    z = walk(seed(), TERMINAL)
    possible = SAFE
    for p in range(4):
        c = CLOCK >> p & 1
        possible = {tick(x | b << 11, c) & 2047 for x in possible for b in (0, 1)}
    if z >> 65 & 2047 not in possible or not z >> 64 & 1:
        raise AssertionError("terminal lock at 0")
    if z & ((1 << 64)-1) != sum((COLUMNS[i] >> 4 & 1) << (64-i) for i in range(1, 65)):
        raise AssertionError("left wall")
    for p in range(13):
        word = "".join(str(COLUMNS[64-i] >> p & 1) for i in range(15))
        if word == DETECTOR:
            raise AssertionError("terminal match at -64")


@dataclass(frozen=True)
class Command:
    index: int
    phase: int
    tape: str
    tick: int
    tap: int
    position: int
    value: int


def commands(word):
    """Track the rightmost return discrepancy for each reached command."""
    if len(word) > 2 and word not in ("000", "001"):
        raise ValueError("unsupported word beyond the two-letter domain")
    initial, site = placement(word)
    start = LEFT+initial-site
    z = walk(seed(), initial)
    root = -80+initial-site+9
    if (walk(z >> (root-start), 1) >> 1) & 1 != 1:
        raise AssertionError("missing raw 1")
    for k, (phase, v) in enumerate(PROGRAM.states(word, 4)):
        if not v:
            break
        j = 3*k+1
        elapsed = 2*launch(3*k, v)-initial
        delta = walk(z, 2 << j) ^ z
        i = delta.bit_length()-1
        if i < 0:
            raise AssertionError("missing tap")
        pin = start+i
        data = walk(z >> i, elapsed) & 1
        yield Command(k, phase, v, elapsed, j, pin+elapsed, data)
        if phase == 1 and v[0] == "1":
            break


def replay(word, edit=None, backend="auto"):
    """Read all physical windows, with an optional separate diagnostic."""
    if len(word) > 2 and word not in ("000", "001"):
        raise ValueError("unsupported word beyond the two-letter domain")
    age, site = placement(word)
    closure()
    row = Row(f"{seed():b}"[::-1], LEFT)
    end = (1022 if word == "000" else TERMINAL-age if site in (-64, 0) else
           next(c.tick for c in commands(word) if c.phase == 1 and c.tape.startswith("1")))
    if site-age-end < LEFT:
        raise AssertionError("short cone")
    flip = None if edit is None else (age+edit[0], site+edit[1])
    _, values = sample(row, ((age+i, site, 15) for i in range(end+1)), backend, flip=flip)
    first = next((i for i, v in enumerate(values) if v == DETECTOR), None)
    return first, values[-1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10")
    args = parser.parse_args()
    print("Common tick and site", placement(args.word))
    for c in commands(args.word):
        print(c)
    print("First alarm and last word", replay(args.word))
    if args.word == "10":
        for e in ((0, -765), (818, 32)):
            print("With edit", e, replay(args.word, edit=e))
