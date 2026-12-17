"""A fixed-period Queue contact for the sparse-frame comparison family."""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.compass_queue.flare_focus.compass_queue_flare_focus import upper
from research.forward_loom.duel.forward_loom_duel import schedule
from research.forward_loom.weights.forward_loom_weights import baseline, lead, middle

GAP = 2147483632
PERIOD = 1 << 28


def age(length):
    """Compute the contact strobe using the chronological length alone."""
    if length < 56 or length % 14:
        raise ValueError("expected whole frames, at least four")
    return baseline(length)+middle(length, (length//14-4)//2)+lead(length, 1)


def shift(clock, k, rank, delta, polarity):
    """Choose a common reference for a pair of ranks. Use small clocks only."""
    unit = delta & -delta
    if delta <= 0 or unit > 1 << k or polarity not in (0, 1):
        raise ValueError("expected a positive gap visible at this tap")
    for i in range((1 << k)//unit):
        now = rank+delta*i
        a = upper(clock, k, now) & 1
        b = upper(clock, k, now+delta) & 1
        if a != b:
            return delta*(i+1)+(0 if b == polarity else 1 << k)
    raise AssertionError("tap failed to change")


def boundary(rank):
    """A necessary three-bit alignment check at a strobe."""
    return ((rank & -rank).bit_length()-1) % 3 == 0


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    for bit in (0, 1):
        plan = schedule(args.m, args.n, bit)
        z = age(len(plan.word))
        print("branch", bit, "contact tick", z*PERIOD)
        print("possible command", boundary(launch(0, plan.word)+z))
