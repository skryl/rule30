"""An intrinsic four-cell test for the two alternating Trim fields."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.trim.compass_trim import BLOCK, LETTER, level
from research.forward_loom.shutter.forward_loom_shutter import decode, source
from research.forward_loom.toggle.forward_loom_toggle import encode as wire
from research.general.orbits.orbits import sample

FIXED = "1010"


def tape(n, m):
    """Build examples. The compiler below operates on a literal tape."""
    if min(n, m) < 0:
        raise ValueError("negative level")
    a, b = "00", "01"
    for _ in range(n):
        a, b = ("".join(BLOCK[int(x)] for x in w) for w in (b, a))
    c = level(1, m)*3 + level(0, m)*3
    return ("".join(LETTER[int(x)] for x in a) + "000"
            + "".join(LETTER[int(x)] for x in c))


def encode(data):
    """The parser counts each field independently."""
    return wire(FIXED, *decode(data))


@dataclass(frozen=True)
class Record:
    backend: str
    generation: int | None
    first_alarm: int | None
    tags: str
    through: int


def replay(n, m, backend="auto"):
    """Follow the ordinary physical and cyclic tag runs independently."""
    data = tape(n, m)
    if decode(data) != (n, m):
        raise AssertionError("invalid levels")
    row = encode(data)
    end = 832 + 286*max(n, m) + 400
    times = [(u, -2, 4) for u in range(end+1)]
    states = [(816+286*i, 10+143*(n-i), 3) for i in range(min(n, m)+1)]
    windows = sorted(times+states)
    mode, raw = sample(row, windows, backend)
    seen = dict(zip(windows, raw, strict=True))
    tags = "".join(seen[w][-1] for w in states)
    if tags != "".join(str(1-i%2) for i in range(len(states))) or any(
            seen[w][0] != "0" for w in states):
        raise AssertionError(("generation states", tags))
    alarm = next((w[0] for w in times if seen[w] == "0011"), None)
    generation = source(data, n+m+5)
    if (generation, alarm) not in [(None, None), (n+1, 832+286*n)]:
        raise AssertionError(("detector disagreement", generation, alarm))
    return Record(mode, generation, alarm, tags, end)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.n, args.m, args.backend))
