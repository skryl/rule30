"""Two successive conditional decrements in ordinary Rule 30 cells."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop.borrow import fit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def packets(bits):
    return tuple(d for q in binary(bits) for d in (q+q, "0"+q, q+q, q+q, q+q, "00"))


def load(bits, g, h, *, j=0, left="0", right="0"):
    if g not in (0, 1) or h not in (0, 1):
        raise ValueError("each control must be one bit")
    west = fit(packets(bits))
    header = f"0{int(g)}{1-g}{1-g}0{int(g==h)}"
    return Row(west+header, j-len(west), left, right)


@dataclass(frozen=True)
class Report:
    engine: str
    incoming: str
    relay: str
    first: str
    second: str
    flags: tuple[int, int]


def replay(bits, g=1, h=1, *, flip=None, j=0, left="0", right="0", backend="auto"):
    """Change the generated first output at index flip, immediately after sampling it."""
    row = load(bits, g, h, j=j, left=left, right=right)
    edit = None
    if flip is not None:
        if not 0 <= flip < len(bits):
            raise ValueError("no such first result bit")
        edit = (6*flip+1, j-6*flip)
    windows = []
    for i in range(len(bits)):
        t, k = 6*i, j-6*i
        windows.extend(((t+1, k, 1), (t+2, k+1, 1), (t+3, k+1, 2)))
    t = 6*len(bits)
    windows.extend(((t, j+1-t, 1), (t+2, j+3-t, 1)))
    engine, values = sample(row, windows, backend, flip=edit)
    a, b = values[-2:]
    values = values[:-2]
    outputs = values[2::3]
    return Report(engine, "".join(values[::3]), "".join(values[1::3]),
                  "".join(s[0] for s in outputs), "".join(s[1] for s in outputs),
                  (int(a), 1-int(b)))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="least significant bit first")
    parser.add_argument("--g", type=int, choices=(0, 1), default=1)
    parser.add_argument("--h", type=int, choices=(0, 1), default=1)
    parser.add_argument("--flip", type=int, help="toggle the chosen incoming result before the relay")
    args = parser.parse_args()
    print(replay(args.bits, args.g, args.h, flip=args.flip))
