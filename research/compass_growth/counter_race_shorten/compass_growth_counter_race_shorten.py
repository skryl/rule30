"""Move a one-head quotient decision with one real Rule 30 bit.

The original and intervened runs use the same deterministic station.
Only the original input is guaranteed to satisfy detector equivalence.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import visit
from research.compass_growth.counter_race_solo.compass_growth_counter_race_solo import Watch, rows, sample_at, taps, tick
from research.compass_growth.counter_race_sum.compass_growth_counter_race_sum import encode, source
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


class Trace(NamedTuple):
    decisions: tuple
    credit_reads: tuple
    debits: int
    zero: int
    next_tick: int
    next_pc: tuple
    first: int | None
    at_probe: Watch | None


class Trial(NamedTuple):
    k: int
    y: int
    probe: tuple
    changed_sites: tuple
    original: Trace
    flipped: Trace
    shortened: Trace


def family(j, r):
    if min(j, r) < 0:
        raise ValueError("negative repetition count")
    return 123+1859*j, 409+1859*(j+r)


def probe(p, k):
    if p < 0 or k < 13:
        raise ValueError("a positive credit is required")
    d = k-12
    return visit(p, 2)+132+10*d, 5-d


def shorten(p, k, longer, shorter):
    """Copy only two cells at time zero, keeping the old continuation."""
    hi = 5-visit(p, 2+k)
    low = hi-1-longer.start
    if low < 0 or low+2 > len(longer.data):
        raise ValueError("field too short")
    pair = str(shorter[hi-1])+str(shorter[hi])
    return Row(longer.data[:low]+pair+longer.data[low+2:],
               longer.start, longer.left, longer.right)


def follow(p, row, *, flip=None, inspect=None):
    """Record through the actual X-zero choice, ignoring the detector as input."""
    a = Watch()
    decisions, credit_reads = [], []
    first = at_probe = zero = None
    debits = 0
    for t, (bits, left) in enumerate(rows(row, flip=flip)):
        if t == inspect:
            at_probe = a
        word = bits >> (-2-left)
        if first is None and word & 15 == 12:
            first = t
        if not a.wait:
            if zero is not None:
                return Trace(tuple(decisions), tuple(credit_reads), debits,
                             zero, t, a.pc, first, at_probe)
            if a.pc[0] in ("stop", "bonus"):
                raise ValueError("parked before a positive transfer")
        sample = sample_at(a.head, bits, left)
        if sample is not None:
            credit_reads.append((t, a.head.place, sample))
        b, order = tick(p, a, taps(word), sample)
        if order is not None:
            decisions.append((t, a.pc, a.head, order))
            if a.pc[0] in ("boot", "refill"):
                if order.action == "reset":
                    zero = t
                else:
                    debits += 1
        a = b


def verify(p, y, trace):
    """After the replay, compare every active instruction with its source."""
    pcs, table = source(p)
    state = State(0, p, y)
    for t, pc, head, order in trace.decisions:
        nxt = state.step(table)
        if (pcs[state.pc], pcs[nxt.pc]) != (pc, order.pc):
            raise AssertionError(("source", t, pc, order, state))
        if pc[0] in ("boot", "refill") and (not state.x) != (not head.place):
            raise AssertionError(("head", t, pc, state, head))
        state = nxt
    if pcs[state.pc] != trace.next_pc or trace.debits != y//13:
        raise AssertionError(("transfer", state, trace.next_pc, trace.debits))


def compare(p, y, k, *, flip=False):
    if p < 0 or not 13 <= k < y or k % 13 in (1, 3, 7, 8, 11, 12):
        raise ValueError("expected an earlier cold amount of at least thirteen")
    if flip and k % 143 != 123:
        raise ValueError("one-bit calibration requires k = 123 mod 143")
    mark = probe(p, k)
    shorter, longer = encode(p, p, k), encode(p, p, y)
    patched = shorten(p, k, longer, shorter)
    hi = 5-visit(p, 2+k)
    sites = tuple(i for i in (hi-1, hi) if longer[i] != patched[i])
    if hi not in sites:
        raise AssertionError("unchanged leading column")
    reference = follow(p, shorter, inspect=mark[0])
    cut = follow(p, patched, inspect=mark[0])
    verify(p, k, reference)
    verify(p, k, cut)
    if cut._replace(first=None) != reference._replace(first=None):
        raise AssertionError("two-cell trace diverged")
    if not flip:
        return sites, cut
    original = follow(p, longer, inspect=mark[0])
    alternate = follow(p, longer, flip=mark, inspect=mark[0])
    verify(p, y, original)
    verify(p, k, alternate)
    if original.at_probe != alternate.at_probe or not original.at_probe.head.wants:
        raise AssertionError("intervention not under the live head")
    if 5-original.at_probe.head.place != mark[1]:
        raise AssertionError("wrong moving site")
    if alternate._replace(first=None) != reference._replace(first=None):
        raise AssertionError("one-bit trace diverged")
    return Trial(k, y, mark, sites, original, alternate, cut)


def replay(p, j, r):
    k, y = family(j, r)
    trial = compare(p, y, k, flip=True)
    old, new = trial.original, trial.flipped
    if (old.next_pc, new.next_pc) != (("tune", False, 6), ("tune", True, 7)):
        raise AssertionError("wrong correction")
    if (old.debits-new.debits, new.next_tick-trial.probe[0], old.next_tick-new.next_tick) != (
            22+143*r, 1629+22308*j, 6292+40898*r):
        raise AssertionError("wrong delay")
    return trial


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p", "j", "r"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    result = replay(args.p, args.j, args.r)
    print("Y", result.y, "to", result.k, "moving flip", result.probe,
          "initial alternative", result.changed_sites)
    for label, path in (("original", result.original), ("flipped", result.flipped),
                        ("initial alternative", result.shortened)):
        print(label, "debits", path.debits, "X zero", path.zero,
              "next", path.next_tick, path.next_pc, "first 0011 in trace", path.first)
