"""Two consecutive two-entry lookups under a population pulse."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_selector.compass_bell_crest_selector import _clock, encode as carrier
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


UPPER = ((0x38DCEB593761, 0x38DCEB59376C), (0x394A7EF27BA9, 0x394A7EF27BFF),
         (0x59568A7C0413, 0x59568A7C05D6), (0x594A1FE9B6F0, 0x594A1FE9B68E))
ORDER = ((75, 225), (228, 78), (78, 228), (225, 180))


def word(a, b, c, d, s):
    i = a+2*b
    instruction = 1-d + 2*((1-d) ^ c)
    return 4*UPPER[i][s] + ((ORDER[i][s] >> (2*instruction)) & 3)


def encode(w, a, b, c, d, launch=True):
    r = carrier(w, a, b, launch)
    binary(str(c)+str(d))
    phi = (-68-435*len(w)) % 34
    v = _clock(word(a, b, c, d, 0), 49, phi)
    return Row(f"{v:049b}"[::-1]+r.data[30:], -19, r.left, r.right)


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    arrival: int
    index: int
    first: int
    second: int
    diagnostic: tuple[int, int, int]


def replay(w, a, b, c, d, backend="auto"):
    r = encode(w, a, b, c, d)
    z = encode(w, a, b, c, d, False)
    t = 68+435*len(w)+17*w.count("1")
    s = w.count("1") % 2
    first = (a, b)[s]
    second = (c, d)[first]
    probes = [(t, t-19, 49), (t+43, t+24, 3), (t+44, t+25, 1)]
    machine, (lane, command, answer) = sample(r, probes, backend)
    if int(lane[::-1], 2) != word(a, b, c, d, s):
        raise AssertionError(("wrong packet", lane))
    if (int(lane[4]), int(lane[30]), int(lane[48])) != (s, a, b):
        raise AssertionError(("wrong operands", lane))
    if tuple(map(int, command)) != (1-d, (1-d) ^ c, first) or int(answer) != second:
        raise AssertionError(("wrong results", command, answer))

    def read(row, delay, flip=None):
        j = 26 if delay == 43 else 25
        return int(sample(row, [(t+delay, t+j, 1)], backend, flip=flip)[1][0])

    diagnostic = (read(r, 43, (t, t-15)), read(r, 44, (t+43, t+26)),
                  read(r, 44, (t+43, t+25)))
    if diagnostic != ((a, b)[1-s], (c, d)[1-first], (1-c, d)[first]):
        raise AssertionError(("wrong diagnostic", diagnostic))
    if read(z, 43) != (a & b):
        raise AssertionError("wrong launch control")
    return Result(machine, len(r.data), t, s, first, second, diagnostic)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    for arg in "abcd":
        parser.add_argument(arg, type=int, choices=(0, 1))
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
