"""Two marked Queue trials report through one contiguous stationary word."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_retry.compass_queue_flare_retry import fuel, launches, pair, tap
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PLATE = 0x616731D99CED277392FC8E7F03E9C0C217
MARKER = 0xAA9C7F2A
PAD = 224
START = 42
LEFT = f"{PLATE:0137b}"
ALARM = "1011000100000"
PICKS = ((15, 0), (17, 0), (18, 1), (21, 0), (28, 0),
         (35, 0), (58, 0), (68, 1), (74, 1))
COLD = 3465
TIMES = (221, 2936)
WORDS = ("00", "01", "10", "11")
EDITS = (("10", "first"), ("11", "first"), ("01", "writer"),
         ("11", "writer"), ("01", "child"), ("11", "child"))


def encode(word):
    z = MARKER | PAD << 32 | fuel(word) << START
    return Row(f"{z:079b}"[::-1], 0, LEFT)


def contacts(word):
    """High source heads with their actual physical coordinates."""
    z = fuel(word)
    return {("first", "writer", "child")[i]: (t, START+t+tap(z, 3*i+1))
            for i, (t, w) in enumerate(launches(word))
            if i < 3 and w.startswith("1")}


def after(sampled, t, j, flip):
    """Convert the pre-intervention sample from orbits to the actual row."""
    if not flip or flip[0] != t or not j <= flip[1] < j+len(sampled):
        return sampled
    k = flip[1]-j
    return sampled[:k]+str(1-int(sampled[k]))+sampled[k+1:]


@dataclass(frozen=True)
class Replay:
    word: str
    edit: str | None
    flip: tuple | None
    hits: tuple
    sparse: tuple
    backend: str


def replay(word, *, edit=None, backend="auto"):
    a, b = pair(word)
    row = encode(word)
    taps = contacts(word)
    if edit is not None and edit not in taps:
        raise ValueError("choose an active first, writer or child site")
    flip = taps.get(edit)
    windows = [(t, j, w) for t in range(COLD+137)
               for j, w in ((15, 60), (292, 13), (844, 3))]
    mode, raw = sample(row, windows, backend, flip=flip)
    hits = []
    sparse = []
    for t in range(COLD+137):
        west, mid, far = raw[3*t:3*t+3]
        west = after(west, t, 15, flip)
        far = after(far, t, 844, flip)
        if mid == ALARM:
            hits.append(t)
        if far == "000" and all(int(west[j-15]) == value for j, value in PICKS):
            sparse.append(t)
        if t >= COLD:
            expected = "".join(str(PLATE >> ((i-25*t) % 137) & 1) for i in range(292, 305))
            if mid != expected:
                raise AssertionError(("steering wake", t, mid, expected))
    expected = tuple(t for t, bit in zip(TIMES, (a and edit != "first",
                                              b and edit not in ("writer", "child")),
                                          strict=True) if bit)
    if tuple(hits) != expected:
        raise AssertionError(("contiguous detector", hits, expected))
    first = {221: (0,), 2936: (790,)}[expected[0]] if expected else ()
    if tuple(sparse) != first:
        raise AssertionError(("sparse predicate", sparse, first))
    return Replay(word, edit, flip, tuple(hits), tuple(sparse), mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in WORDS:
        print(replay(word, backend=args.backend))
    for word, kind in EDITS:
        print(replay(word, edit=kind, backend=args.backend))
