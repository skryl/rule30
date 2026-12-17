"""Test one marked phase twice on a 37-bit Rule 30 installation."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("", "1"))
BASE = 0x1E5F68EC78


def pair(word):
    if len(binary(word)) != 2:
        raise ValueError("supply two bits")
    return tuple(map(int, word))


def fuel(word):
    a, b = pair(word)
    return BASE ^ (a << 32) ^ ((1-b) << (24 if a else 21))


def encode(n, word):
    if n < 0:
        raise ValueError("negative station index")
    return Row(f"{fuel(word):037b}"[::-1], 9+13*n, LEFT)


def launches(word):
    pair(word)
    return tuple((2*(launch(3*i, u)-launch(0, word)), u)
                 for i, (_, u) in enumerate(PROGRAM.states(word, 3)))


def tap(z, j):
    return (evolve(z, 2 << j) ^ z).bit_length()-1


@dataclass(frozen=True)
class Replay:
    word: str
    ordinary_marks: tuple
    edit: str | None
    through: int
    first: int | None
    backend: str


def replay(n, word, *, edit=None, backend="auto"):
    x = encode(n, word)
    a, b = pair(word)
    z = fuel(word)
    start = x.start
    second = 24 if a else 21
    if ((evolve(z, 2) ^ z) >> 35 or evolve(z, 1) >> 36 != 1 or
            tap(z, 1) != 32 or tap(z, 4) != second or
            x[start+32] != a or x[start+second] != b):
        raise AssertionError("wrong input taps or moving program")
    commands = launches(word)
    marks = tuple(t for j, (t, tape) in enumerate(commands) if not j % 2 and tape.startswith("1"))
    expected = {"00": None, "01": 4451, "10": 194, "11": 205}[word]
    flip = None
    if edit:
        if word == "11" and edit == "first":
            flip, expected = (0, start+32), 4451
        elif word == "01" and edit == "middle":
            flip, expected = (6, start+27), 392
        elif word == "01" and edit == "generated":
            flip, expected = (790, start+804), 4528
        else:
            raise ValueError("use first on 11 or middle or generated on 01")
    through = 4528+26*n
    windows = [(i, -2, 4) for i in range(through+1)]
    checks = []
    if not a:
        checks.append((6, start+27, 1))
    if word == "01" and edit != "middle":
        if tap(z, 7) != 14:
            raise AssertionError("incorrect generated tap")
        checks.append((790, start+804, 1))
    all_windows = sorted(windows+checks)
    mode, raw = sample(x, all_windows, backend, flip=flip)
    cells = dict(zip(all_windows, raw, strict=True))
    if [cells[key] for key in checks] != ([str(b), "0"] if len(checks) == 2 else
                                         [str(b)] if checks else []):
        raise AssertionError("head mismatch")
    hit = next((t for t, j, w in windows if cells[t, j, w] == "0011"), None)
    if expected is not None:
        expected += 26*n
    if hit != expected:
        raise AssertionError(("first stationary alarm", hit, expected))
    return Replay(word, marks, edit, through, hit, mode)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--station", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for word in ("00", "01", "10", "11"):
        print(replay(args.station, word, backend=args.backend))
    for word, site in (("11", "first"), ("01", "middle"), ("01", "generated")):
        print(replay(args.station, word, edit=site, backend=args.backend))
