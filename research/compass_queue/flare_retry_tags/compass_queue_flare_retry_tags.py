"""Verify the moving Retry tags independently on an exact Rule 30 cone."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare_retry.compass_queue_flare_retry import encode, fuel, launches
from research.general.orbits.orbits import sample

WORDS = "00", "01", "10", "11"
SEEDS = {fuel(w) >> 17: w for w in WORDS}
EDITS = {("10", "first"): (0, 32, 4096), ("11", "first"): (0, 32, 1024),
         ("01", "middle"): (6, 27, 2048), ("01", "generated"): (790, 804, 1024)}


def advance(z):
    return z ^ (z >> 1 | z >> 2)


@lru_cache(maxsize=2048)
def recover(z):
    """Decode the last twenty bits through the rightmost one."""
    for _ in range(512):
        if z in SEEDS:
            return SEEDS[z]
        z = advance(z)
    return None


def tags(z):
    """Read twenty-two bits starting twenty-five cells left of the rightmost one."""
    return z >> 14 & 255 == 0xAF, z & 16383 == 0x1420


@dataclass(frozen=True)
class Trace:
    word: str
    edit: str | None
    first: int | None
    period: int
    backend: str


def trace(n, word, *, edit=None, backend="auto"):
    x = encode(n, word)
    effective = word
    start = 0
    period = 2048 if word[0] == "1" else 1024
    flip = None
    if edit is not None:
        if (word, edit) not in EDITS:
            raise ValueError("invalid intervention")
        start, j, period = EDITS[word, edit]
        flip = start, x.start+j
        effective = "01" if word == "11" else "00"
    windows = [(t, x.start+11+t, 26) for t in range(start+period+1)]
    mode, raw = sample(x, windows, backend, flip=flip)
    first = None
    z = fuel(word) >> 11
    base = None
    for t, bits in enumerate(raw):
        obs = int(bits[::-1], 2)
        if flip and start == t:
            # sample returns the row immediately before the intervention.
            delta = 1 << (flip[1]-windows[t][1])
            z ^= delta
            obs ^= delta
        if t == start:
            base = z
        if z != obs or z.bit_length() != 26:
            raise AssertionError(("ray", t, z, obs))
        if not edit and recover(obs >> 6) != word:
            raise AssertionError(("input", t, word))
        active = tags(obs)
        expected = effective[0] == "1" and t % 32 == 0, effective == "01" and t % 1024 == 790
        if active != expected:
            raise AssertionError(("tags", t, active, expected))
        if any(active) and first is None:
            first = t
        z = advance(z)
    if obs != base:
        raise AssertionError("period did not close")
    goal = next((t for i, (t, tape) in enumerate(launches(effective))
                 if i % 2 == 0 and tape.startswith("1")), None)
    if first != goal:
        raise AssertionError(("first", first, goal))
    return Trace(word, edit, first, period, mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--station", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for w in WORDS:
        print(trace(args.station, w, backend=args.backend))
    for w, site in EDITS:
        print(trace(args.station, w, edit=site, backend=args.backend))
