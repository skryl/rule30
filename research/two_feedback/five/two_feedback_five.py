"""A Rule 30 five-state controller with a fixed alarm and one-site choices."""
import argparse
from typing import NamedTuple

from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import compact
from research.two_feedback.parity.two_feedback_parity import DETECTOR


PACKETS = (78, 238, 26, 50, 178)
SLOTS = ((140453, 140453, 140453), (402597, 140453, 140453))
MAPS = ((3, 4, 0, 1, 2), (0, 1, 4, 3, 2))
SEAL = (
    345039, 515748, 181930, 84458, 279732, 354728, 160707,
    344357, 213806, 385022, 85092, 132616, 492761, 380353,
    343034, 332137, 350144, 348935, 495549, 461481, 288355,
    433841, 168429, 282300, 434661, 437749, 347863, 361762,
    172967, 353085, 425202, 344630, 351004, 365623, 311450,
    268321, 470942, 135017, 421114, 391354, 181695, 334527,
    279219, 466220, 45805, 104593, 138440, 519962, 385745,
    377002, 134040, 369433, 56968, 141818, 355791, 98907,
    126376, 91846, 223665, 460028, 283990, 304377, 316585,
    348376, 329757,
)

def _check(w, s):
    if s not in range(5) or any(b not in (0, 1) for b in w):
        raise ValueError("expected a bit sequence and a state between 0 and 4")


def evaluate(w, s=2):
    """Apply the two symbolic permutations in chronological order."""
    w = tuple(w)
    _check(w, s)
    for b in w:
        s = MAPS[b][s]
    return s


def execute(w, s=2):
    """Execute raw 13-tick Rule 30 turns with the proved packet truncation."""
    w = tuple(w)
    _check(w, s)
    z = PACKETS[s]
    for b in w:
        for q in SLOTS[b]:
            z = _evolve((z << 19) | q, 13)
        z &= 255
    return PACKETS.index(z)


def board(w, s=2):
    """Use the compact checked guard, adding more clocks if necessary.

    The general length-only proof uses d = 2048*n. Every smaller
    multiple of eight that passes the strip test has its own proof.
    """
    w = tuple(w)
    _check(w, s)
    qs = tuple(q for b in w for q in SLOTS[b])+SEAL
    n = len(qs)+41
    d = 8*((7*n+47)//48)
    # The 41 terminal clocks count as part of the mixed prefix.
    qs += (280326,)*41
    while True:
        tape = compact(qs, d, 1)
        if tape is not None:
            break
        if d == 2048*n:
            raise AssertionError("the uniform guard failed")
        d = min(2048*n, 2*d)
    return Row(tape+f"{PACKETS[s]:08b}"[::-1], -66*(n+d), "10")


class Trace(NamedTuple):
    states: tuple[int, ...]
    commands: tuple[int, ...]
    hits: tuple[int, ...]
    date: int


def replay(w, s=2, edit=None):
    """Replay one complete Rule 30 cone through the terminal exclusion time.

    Commands are sampled before an optional inversion of exactly one cell
    on the indicated zero-based slot. No register or tape is reloaded.
    """
    w = tuple(w)
    if edit is not None and (not isinstance(edit, int) or not 0 <= edit < len(w)):
        raise ValueError("the edit must name a slot")
    row = board(w, s)
    turns = (len(row.data)-8)//72
    date = 13*turns+4
    horizon = 13*turns+27
    lo, hi = -64-horizon, 72+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    states, commands, hits = [], [], []
    for tick in range(horizon+1):
        if tick <= 39*len(w) and tick % 39 == 0:
            j = tick//39
            pos = 6*turns-18*j-lo-tick
            states.append(PACKETS.index((z >> pos) & 255))
            if j < len(w):
                commands.append((z >> (pos-1)) & 1)
                if edit == j:
                    z ^= 1 << (pos-1)
        if (z >> (-64-lo-tick)) & ((1 << 137)-1) == DETECTOR:
            hits.append(tick)
        z ^= (z >> 1) | (z >> 2)
    return Trace(tuple(states), tuple(commands), tuple(hits), date)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--state", type=int, default=2)
    parser.add_argument("--edit", type=int)
    args = parser.parse_args()
    print(replay(tuple(map(int, args.word)), args.state, args.edit))
