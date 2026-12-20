"""Detect a failed debit by following a straight line through Rule 30 spacetime."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay import bobbin_relay_rail_twenty_three_meter as meter
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WORD = "0110101010101"


def line(t):
    return (-638-13*t)//27


@dataclass(frozen=True)
class Report:
    broken: int | None
    word: int | None


def listen(row: Row, through: int, *, backend="auto"):
    """First broken 12-tick repetition and first complete word on the exact line.

    The two dates can differ. An empty result only describes the observed
    prefix. No instruction lengths, operand values or counter states enter.
    """
    if through < 0:
        raise ValueError("negative time limit")
    # Over any twelve ticks the right edge moves five or six cells west.
    # Nineteen sites therefore contain the entire diagonal of interest.
    name, cells = sample(row, ((t, line(t)-18, 19) for t in range(through+1)), backend)

    def previous(t, age):
        return cells[t-age][18+line(t)-age-line(t-age)]

    broken = word = None
    for t in range(12, through+1):
        if cells[t][-1] == previous(t, 12):
            continue
        if broken is None:
            broken = t
        if 27*line(t)+13*t == -638:
            diagonal = "".join(previous(t, k) for k in range(12, -1, -1))
            if diagonal == WORD:
                word = t
                break
    return name, Report(broken, word)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("ops")
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    parser.add_argument("--through", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    row = meter.install(args.a, args.b, args.ops, args.carry)
    through = args.through if args.through is not None else 540*len(args.ops)+7
    name, result = listen(row, through, backend=args.backend)
    print(name, "through", through)
    for label, tick in (("First clock break", result.broken), (WORD, result.word)):
        if tick is not None:
            print(label, "ends at tick", tick, "site", line(tick))
        else:
            print(label, "absent in this window")


if __name__ == "__main__":
    main()
