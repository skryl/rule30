"""Necessary tap geometry and a conditional bounded source search."""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import binary


def radius(start, period, right, allowance=0):
    if period <= 0 or allowance < 0:
        raise ValueError("positive left period and nonnegative allowance required")
    return max(0, right+period+allowance-start)


def cutoff(word, start, period, right, allowance=0):
    """Last command in East.search, inclusive. This uses no moving clock."""
    size = radius(start, period, right, allowance)
    return ((2*size+launch(0, binary(word))).bit_length()-1)//3


def search(program, mark, word, start, period, right, allowance=0):
    """The answer is exhaustive only if the East.timely hypothesis holds."""
    if not 0 <= mark < len(program.rules):
        raise ValueError("invalid phase")
    limit = cutoff(word, start, period, right, allowance)
    return any(p == mark and w.startswith("1") for p, w in program.states(word, limit))


def east(start, period, clock_period, age, command, tape):
    """Lower bound on the absolute position at this nonempty launch."""
    if clock_period <= 0 or age < 0 or command < 0 or not binary(tape):
        raise ValueError("positive clock, nonnegative ages and a nonempty tape required")
    radius(start, period, 0)
    j = 3*command
    elapsed = launch(j, tape)-age
    if elapsed < 0:
        raise ValueError("launch before origin")
    return start-period+clock_period*(elapsed-(4 << j))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10000")
    parser.add_argument("--start", type=int, default=-800559858)
    parser.add_argument("--period", type=int, default=533)
    parser.add_argument("--right", type=int, default=14)
    parser.add_argument("--allowance", type=int, default=0)
    args = parser.parse_args()
    print("Last candidate command",
          cutoff(args.word, args.start, args.period, args.right, args.allowance))
