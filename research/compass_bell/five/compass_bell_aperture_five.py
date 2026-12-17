"""Compile width-five programs for a stationary 01 detector on Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.five_pulse.five_pulse import ACT, compile_formula, instantiate
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.duet.watch_duet import bits, crossing
from research.watch.far.watch_far import BLOCK, commands
from research.watch.program.watch_program import STABLE, WALL
from research.watch.relay.watch_relay import outward
from research.watch.store.watch_store import _back, left_cone

TEXT = bytes.maketrans(b"\0\1", b"01")

# Physical words in the order of the source five-state register.
WORDS = (
    0xd0dc6ec00797fb4890fc80073757,
    0x72df0265d8d07c792c0480073757,
    0x48b227e4a24332ffac0480073757,
    0xb8099b829a7b87926eb3397c353f,
    0xab6772d7226de9366eb3397c353f,
)
SPELL = {"A": "qrrpq", "B": "ppprp", "C": "qqrrp"}
STEPS = {"p": (5, 272646610616303), "q": (6, 111920715120607),
         "r": (3, 246169868270975)}


def formula(f, assignment):
    """Replace each occurrence of an atom by one of B and C."""
    return instantiate(compile_formula(f), assignment)


def pieces(program):
    """Run the source program from right to left."""
    for command in reversed(program):
        for step in SPELL[command]:
            turns, pulses = STEPS[step]
            yield crossing(turns, bits(pulses, 48))
            yield crossing(21)


def install(program, left):
    """Compile the commands backward, preserving the required left extent."""
    size = len(left)
    for head, pulses in reversed(tuple(pieces(program))):
        left = (head + _back(left, pulses))[:size]
    return left[::-1].translate(TEXT).decode()


@lru_cache(maxsize=4)
def rail(program, full):
    n = len(program)
    blocks = 2720*n+2
    origin = 1536*n+12*blocks
    size = origin+(155*(2448*n+3*blocks+9) if full else 85680*n+151)
    left = left_cone(commands(blocks-2, ""), size)
    left = (outward(BLOCK, 12)*blocks + left)[:size]
    return origin, install(program, left)


def encode(program, initial=0, *, full=True):
    if any(c not in SPELL for c in program) or initial not in range(5):
        raise ValueError("expected ABC letters and a state in 0..4")
    origin, left = rail(program, full)
    return Row(left+f"{WORDS[initial]:0112b}"[::-1], origin+1-len(left),
               WALL.translate(TEXT).decode(), "0")


@dataclass(frozen=True)
class Trace:
    backend: str
    visits: tuple
    answer: int
    first: int | None
    through: int


def replay(program, initial=0, backend="auto", *, full=False):
    row = encode(program, initial, full=full)
    n = len(program)
    contact = 85680*n+90
    through = contact+60
    origin = 1536*n+12*(2720*n+2)
    checkpoints = [(4080*j, origin+1-1536*j, 112) for j in range(n+1)]
    windows = [(t, 0, 3) for t in range(through+1)]
    windows += checkpoints + [(through, 1, 13)]
    windows.sort()
    device, results = sample(row, windows, backend)
    state = initial
    visits = []
    first = None
    for (t, site, _), data in zip(windows, results):
        if site == 0:
            if data[:2] == "01" and first is None:
                first = t
            if t == contact:
                answer = int(data[2])
        elif site == 1:
            terminal = int(data[::-1], 2)
        else:
            if visits:
                state = ACT[program[-len(visits)]][state]
            if int(data[::-1], 2) != WORDS[state]:
                raise AssertionError(("wrong register word", t, site, state))
            visits.append((t, site, state))
    expected = (WORDS[state] >> 3) & 1
    if answer != expected or first != (contact+1 if expected else None):
        raise AssertionError((answer, first, expected))
    if not expected and terminal not in STABLE:
        raise AssertionError(("no certified silent prefix", terminal))
    return Trace(device, tuple(visits), answer, first, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="ABC instructions, rightmost executed first")
    parser.add_argument("--initial", type=int, default=0, choices=range(5))
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    a = parser.parse_args()
    print(replay(a.program, a.initial, a.backend, full=a.full))
