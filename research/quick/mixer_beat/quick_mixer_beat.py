"""Read site 1 with a six-sample window on the autonomous Mixer."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from research.general.orbits.orbits import sample
from research.quick.arrival.quick_arrival import SITES
from research.quick.mixer.quick_mixer import left_cycle
from research.general.rule30.rule30 import Row, binary


RHYTHM = ("011000000000001011000000000001"
          "011010000111100000000001"
          "011000000000001011000000000001"
          "011001011001011100001101")
WORD = "111001"


@lru_cache(maxsize=4)
def west(end):
    # The infinite Mixer rail is common to every run. Materialize
    # exactly as much as can possibly affect any sampled cell.
    return "".join(map(str, reversed(left_cycle(["sample", "emit"], end+1))))


def delay(k):
    """Eastern half-line for one of the thirty verified examples."""
    if not 0 <= k <= 29:
        raise ValueError("slot must be between 0 and 29")
    lean = REPO_ROOT / "Rule30" / "QuickMixerDelay.lean"
    x = int(lean.read_text().split("def base := ")[1].splitlines()[0], 0)
    if k < 29:
        x ^= 1 << (SITES[k]-1)
    return f"{x:0922b}"[::-1]


def reports(column):
    """End ticks. No access to the input, the phase or any neighbor."""
    return tuple(i for i in range(len(WORD)-1, len(column))
                 if column.startswith(WORD, i-len(WORD)+1))


@dataclass(frozen=True)
class Run:
    backend: str
    operands: str
    hits: tuple
    column: str


def replay(east, end, tail="0", backend="auto"):
    """Compare actual cells on every tick to the local alarm and operands."""
    if not binary(east).startswith(f"{39592:016b}"[::-1]):
        raise ValueError("sites 1 through 16 must encode 39592")
    if end < 0:
        raise ValueError("negative replay horizon")
    seed = Row(west(end)+east, -end, right=tail)
    engine, frames = sample(seed, ((t, 1, 10) for t in range(end+1)), backend)
    col = "".join(row[0] for row in frames)
    hits = reports(col)
    operands = "".join(row[9] for row in frames[49::108])
    first = operands.find("1")
    expected = tuple(range(102+108*first, end+1, 108)) if first >= 0 else ()
    assert hits == expected
    assert hits == tuple(t for t, b in enumerate(col) if b != RHYTHM[t % 108])
    assert hits == tuple(t+1 for t, row in enumerate(frames[:-1])
                         if row.startswith("00001"))
    assert all(col[t] == "1" for t in hits)
    return Run(engine, operands, hits, col)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("slot", type=int, nargs="?", default=29)
    p.add_argument("--extra", type=int, default=3, help="additional periods")
    p.add_argument("--backend", default="auto")
    a = p.parse_args()
    if a.extra < 0:
        p.error("use a nonnegative extra period count")
    out = replay(delay(a.slot), 102+108*(a.slot+a.extra), backend=a.backend)
    print(out.backend, "sampled operands", out.operands)
    print("111001 ends at", *out.hits)
    t = out.hits[0]
    print("waiting", RHYTHM[92:103], "actual", out.column[t-10:t+1])
