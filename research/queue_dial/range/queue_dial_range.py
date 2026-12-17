"""Compute the two common reference dates for Dial Range.

Only the arithmetic is evaluated here. Even the shortest admissible
physical plan has more than 2**579 ticks before its reference contact.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from math import prod

from research.queue_dial.train.queue_dial_train import age, check_source, tape


def price(r):
    """Odd factor in the timestamp of the written train."""
    if r < 0:
        raise ValueError("negative weight")
    return ((32 << (2*r))+7)//3


@dataclass(frozen=True)
class Plan:
    width: int
    budget: int

    def __post_init__(self):
        if self.width < 289 or self.budget <= 0 or self.budget % 2 != 1:
            raise ValueError("width must be at least 289 and budget positive odd")

    @property
    def date(self):
        return (26*self.budget) << (2*self.width+1)

    @classmethod
    def wide(cls, n):
        return cls(n, prod(price(r) for r in range(n+1)))


@dataclass(frozen=True)
class Case:
    period: int
    initial: int
    wait: int
    report: int
    pin: int


def place(plan, xs):
    """One time shift and one strobe for both inputs in a pair."""
    short = tape(xs, True)
    q, remainder = divmod(plan.budget, price(xs.count("1")))
    if len(xs) > plan.width or remainder:
        raise ValueError("prefix does not fit this plan")
    period = (26*q) << (2*(plan.width-len(xs)))
    u = period*age(0, short)
    t = plan.date
    return Case(period, u, t-u, 130*t+935-u, 41*(t+7)+6)


def check(plan, xs):
    c = place(plan, xs)
    source = check_source(xs)
    if (c.period & -c.period).bit_length()-1 + source.rank != 2*plan.width+3:
        raise AssertionError("wrong rank")
    if c.initial % 13 or c.wait <= 0 or c.wait != (c.period//2)*source.contact:
        raise AssertionError("phase or date")
    if c.report-c.wait != 32+129*((c.pin-6)//41):
        raise AssertionError("receiver delay")
    return c


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=289)
    parser.add_argument("digits", nargs="*", default=["", "01", "10", "1"*289])
    args = parser.parse_args()
    plan = Plan.wide(args.width)
    cases = [check(plan, xs) for xs in args.digits]
    print(f"master contact date has {plan.date.bit_length()} binary digits")
    print(f"{len(cases)} pairs, {len({c.report for c in cases})} distinct alarm dates")
