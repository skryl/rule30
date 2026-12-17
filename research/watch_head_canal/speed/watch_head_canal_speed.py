"""Conditional decision bound for a causal return from an actual Queue tap."""
from argparse import ArgumentParser
from fractions import Fraction

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import binary
from research.watch_head_canal.east.watch_head_canal_east import radius


def minimum(length):
    """Smallest launch multiplier among words that start with a one."""
    if length < 1:
        raise ValueError("a marked tape is nonempty")
    return (32 * 8**(length-1) + 17)//7


def threshold(length):
    return 1-Fraction(4, minimum(length))


def rate_parts(rate):
    if not isinstance(rate, (Fraction, int)) or not 0 <= rate < 1:
        raise ValueError("use an exact nonnegative rate below one")
    return rate.numerator, rate.denominator


def enough(rate):
    """Minimum length to which the strict geometric estimate applies."""
    a, b = rate_parts(rate)
    n = 1
    while (b-a)*minimum(n) <= 4*b:
        n += 1
    return n


def cutoff(word, start, period, right, rate, allowance=0):
    """Last included command. The rational is reduced before computing the bound."""
    a, b = rate_parts(rate)
    R = radius(start, period, right, allowance)
    size = b*R+(b-a)*launch(0, binary(word))
    return (size.bit_length()-1)//3


def search(program, phase, word, start, period, right, rate, allowance=0):
    """Finite test. A negative requires the marked-launch reachability premise."""
    if not 0 <= phase < len(program.rules):
        raise ValueError("invalid marked phase")
    last = cutoff(word, start, period, right, rate, allowance)
    return any(p == phase and tape.startswith("1") for p, tape in program.states(word, last))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="10000")
    parser.add_argument("--rate", type=Fraction, default=Fraction(2, 5))
    parser.add_argument("--start", type=int, default=-800559858)
    parser.add_argument("--period", type=int, default=533)
    parser.add_argument("--right", type=int, default=14)
    parser.add_argument("--allowance", type=int, default=0)
    args = parser.parse_args()
    length = enough(args.rate)
    print("Conditional return rate", args.rate)
    print("Required minimum marked length", length)
    print("Strict threshold for this length", threshold(length))
    print("Last included command", cutoff(**vars(args)))
