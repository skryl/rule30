"""Strike relay. Replay a true moving head on a short receiver.

The optional queue_veto_front binary gets the exact rank from an
exhaustive 128-site moving strip. The contact replay starts at the
read with a shortened two-link receiver, on separate ordinary and
diagnostic trajectories.
"""
from argparse import ArgumentParser
from itertools import product

from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import sample
from research.queue_veto.front.queue_veto_front import install, native_period, short_period, source, train
from research.queue_veto.generated.queue_veto_generated import wall
from research.queue_veto.parity.queue_veto_parity import walk
from research.queue_veto.uniform.queue_veto_uniform import backward
from research.general.rule30.rule30 import Row


DRIVE = (2, 1, 2, 1, 2, 1)


def check_gate():
    for u in range(32):
        start = 234+(u << 8)
        if tuple(walk(start, t) & 3 for t in range(6)) != DRIVE:
            raise AssertionError("early leak")
        if walk(start, 6) & 1 != (walk(start, 1) >> 8) & 1:
            raise AssertionError("relay")
    return 32


def times(label):
    """Recompute both source ages and the fixed date from the width."""
    cells, m, entry, _, _ = install(label)
    q = 2 << len(cells)
    pick = (7 << m)-q
    activation = entry-q+source(label)
    if activation != pick+(6 << m)*(label.count("1") % 2):
        raise AssertionError("source age")
    return pick, activation, (pick+6)+72+129*(pick+7)


def experiment(label, pin, pulse, backend="auto"):
    gap = (1-pin)//2-1
    if gap < 0:
        raise ValueError("tap must be west")
    upper = walk(pulse << -pin, gap)
    flag = label.count("1") % 2
    if upper & 1 or (walk(upper, 1) & 1) != flag:
        raise AssertionError("bad handoff")
    west = (wall(PHASE)*2)[:578][::-1]+f"{STOCK:030b}"[::-1]
    row = Row(backward(west, DRIVE)+f"{234:08b}"[::-1]+f"{upper:b}"[::-1], -501)
    # Two links end at site 82, contact 113. The live moving head
    # at 115 updates once, then feeds the same relay at 113.
    windows = [(1, 116, 1), (6, 83, 31)]
    result = []
    for edit in (0, 1):
        mode, (rank, contact) = sample(row, windows, backend,
                                              flip=(0, 115) if edit else None)
        _, trace = sample(row, [(i, 0, 2) for i in range(352)], backend,
                          flip=(0, 115) if edit else None)
        if int(rank) != flag ^ edit or int(contact[::-1], 2) != STOCK+((flag ^ edit) << 30):
            raise AssertionError("wrong drive")
        hit = next((i for i, line in enumerate(trace) if line == "01"), None)
        miss = next((i for i in range(13, len(trace)) if trace[i][0] != trace[i-13][0]), None)
        if (hit, miss) != ((None, None) if flag ^ edit else (336, 337)):
            raise AssertionError((label, edit, hit, miss))
        result.append((hit, miss))
    return mode, tuple(result)


def survey(executable=None):
    check_gate()
    result = {}
    for n in ((1, 2) if executable else (1,)):
        labels = ["".join(bits) for bits in product("01", repeat=n)]
        pulses = [train(label) for label in labels]
        rows = (native_period(executable, 16*n, pulses) if executable else
                [short_period(p) for p in pulses])
        for label, pulse, (pin, peak, end) in zip(labels, pulses, rows):
            if pin != peak.bit_length()-65 or end >> (64+pin):
                raise AssertionError("invalid tap")
            result[label] = (pin, times(label), experiment(label, pin, pulse))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", metavar="EXECUTABLE")
    for key, value in survey(parser.parse_args().full).items():
        print(key, *value)
