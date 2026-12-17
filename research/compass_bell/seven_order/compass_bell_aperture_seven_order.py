"""Locate the 14 active binary source instructions per physical transit.

The offsets are relative to each frame start. The binary source grows
too quickly for direct full replay out to these frames.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_bell.seven_duet.compass_bell_aperture_seven_duet import flight, read_time
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import emit
from research.compass_bell.seven_loop.compass_bell_aperture_seven_loop import DELAY, expected
from research.compass_bell.seven_source.compass_bell_aperture_seven_source import ALPHABET, INDEX, SIZE, token
from research.general.orbits.orbits import sample


STAGES = (0, 1, 2, 3, 4, 4, 4, 5, 5, 6, 7, 8, 8, 9)
SITES = (30, 29, 24, 19, 15, 17, 18, 16, 17, 17, 16, 16, 18, 17)


@dataclass(frozen=True)
class Command:
    frame: int
    site: int
    bit: int
    phase: int
    relative: int


def offset(scale, frame, site, bit):
    d = INDEX["dc", frame % 7, bit, bit]
    return 8460*(1 << scale)+SIZE*(frame+site)+d


def commands(n, a, b, backend="auto"):
    if n <= 0:
        raise ValueError("at least one transit is needed")
    points = [(read_time(k)+DELAY[r], 15*(n-1-k)+j, 1)
              for k in range(n) for r, j in zip(STAGES, SITES)]
    _, bits = sample(flight(n, a, b), points, backend)
    values = expected(a, b)
    special = {5: 1-b, 6: a & (1-b), 8: 1-b, 11: 1-a}
    result = []
    for i, ((frame, site, _), bit) in enumerate(zip(points, bits)):
        x = int(bit)
        scale = (150+15*n).bit_length()+frame
        j = offset(scale, frame, site, x)
        phase = j % SIZE
        item = ALPHABET[phase]
        if x != special.get(i % 14, values[STAGES[i % 14]]):
            raise AssertionError(("physical bit", n, a, b, i))
        if item != ("dc", frame % 7, x, x) or token(item)[phase] != 1:
            raise AssertionError(("head", item, phase))
        if tuple(emit(0, item)) != (("dd", frame % 7, x, x),):
            raise AssertionError(("appendant", item))
        if result and (frame, j) <= (result[-1].frame, result[-1].relative):
            raise AssertionError(("order", frame, j))
        result.append(Command(frame, site, x, phase, j))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=2)
    args = parser.parse_args()
    for a, b in product(range(2), repeat=2):
        trace = commands(args.n, a, b)
        print(a, b, len(trace), [c.phase for c in trace[:14]])
