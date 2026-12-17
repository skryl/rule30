"""Source-only replay of two generated probes, twenty commands apart."""

from research.track.signal.track_signal import trace, encode
from research.track.span.track_span import age

P = "00100"


def dates(w):
    step = len(w)//5
    if (len(w) != 5*step or step <= 0 or step & (step-1)
            or w[::step] not in ("00000", P)):
        raise ValueError("expected five equally spaced grid letters with power-of-two step")
    b = int(w[2*step])
    rank = 40*len(w)-10
    epoch = age(0, encode(w))
    elapsed = ((2053+8830588026886*b) << rank)-epoch
    return rank, elapsed


def replay(w):
    rank, elapsed = dates(w)
    epoch = age(0, encode(w))
    probes = {}
    for i, tape in trace(P, w, rank+10):
        if i in (rank-20, rank):
            probes[i] = (tape[0], len(tape), age(i, tape)-epoch)
    first, second = probes[rank-20], probes[rank]
    if second[2] != elapsed:
        raise AssertionError("incorrect date")
    if first[2]+(1 << (rank-20)) >= second[2]:
        raise AssertionError("early voltage does not precede second launch")
    return first[:2], second[:2], not tape
