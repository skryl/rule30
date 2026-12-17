"""A generated Rule 30 switch controls every future read in a repeating circuit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.turn.hidden_tile_turn import _inverse, _under, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

BLOCK = f"{0x30DB91300F3AC6A66A5F5B958E7502E58C6C62:0151b}"[::-1]
HEADER = "".join(str((0xE60CE >> (2 * j)) & 3) for j in range(10)).ljust(17, "0")


@lru_cache(maxsize=4)
def _prefix(count):
    data = BLOCK
    for _ in range(count - 1):
        data = _inverse(_under(data, 78), 10, HEADER)[3 * 88:] + BLOCK
    return data


def preview(count, bit=0):
    if not isinstance(count, int) or count <= 0 or bit not in (0, 1):
        raise ValueError("choose a positive round count and an initial bit")
    return Row(_prefix(count) + str(int(bit)), -151 * count, "0", "0")


@dataclass(frozen=True)
class Result:
    switches: str
    intervention: tuple[int, int] | None
    changed: str | None


def replay(count, bit=0, *, clear=None, backend="auto"):
    row = preview(count, bit)
    if clear is not None and (not isinstance(clear, int) or not 0 <= clear < count):
        raise ValueError("choose a valid round")
    probes = []
    for i in range(count):
        t, j = 88 * i, -63 * i
        probes.extend([(t, j - 151, 152), (t + 10, j - 141, 138)])
    if any(j - t < row.start for t, j, _ in probes):
        raise AssertionError("western boundary entered an observation")

    def switches(flip):
        name, samples = sample(row, probes, backend, flip=flip)
        output = ""
        b = int(bit)
        for i in range(count):
            source, new = samples[2 * i:2 * i + 2]
            if source != BLOCK + str(b):
                raise AssertionError(("switch generator changed", i))
            if new != packet("N" if b else "1") + "1":
                raise AssertionError(("gate did not receive the generated control", i))
            output += new[-3]
            b = 1 if flip and clear == i else 1 - b
        return name, output

    name, original = switches(None)
    flip = changed = None
    if clear is not None:
        flip = (88 * clear + 10, -63 * clear - 4)
        changed = switches(flip)[1]
        if any((original[i] != changed[i]) != (original[clear] == "1")
               for i in range(clear + 1, count)):
            raise AssertionError("wrong dependence on the selected bit")
    return name, Result(original, flip, changed)


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("count", type=int)
    arg.add_argument("--bit", type=int, default=0)
    arg.add_argument("--clear", type=int)
    arg.add_argument("--backend", default="auto")
    args = arg.parse_args()
    print(*replay(args.count, args.bit, clear=args.clear, backend=args.backend))
