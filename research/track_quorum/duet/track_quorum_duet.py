"""A two-tick 11 detector for an ordered family of unshifted Queue words.

The example family F(j) = 1**j + '0' is deliberately small. The formal
universal instance in TrackQuorumDuetResult uses the existing Twin.Fixed
family, whose rules and words are far too large to materialize here.
"""

from dataclasses import dataclass
from typing import Callable

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import binary
from research.track_pair_read.overview.track_pair_read import written
from research.track_pair_read.overview.track_pair_read_serial import mark, panel, proposal
from research.track_quorum.fast.track_quorum_gate import tap


@dataclass(frozen=True)
class Family:
    tape: Callable[[int], str]
    rank: Callable[[int], int]


def unary(i):
    return "1"*i+"0"


SMALL = Family(unary, lambda i: 3*i+1)


def pack(i, h, padding=0):
    if min(i, padding) < 0:
        raise ValueError("negative label parameter")
    return "0"*padding+"1"+"0"*i+"1"+binary(h)


def label(strobe):
    if strobe < 0:
        raise ValueError("negative strobe")
    n = max(0, strobe.bit_length()-1)//5
    payload = strobe >> (4*n)
    return "".join(str(payload >> i & 1) for i in range(n))


def decode(z):
    v = proposal(z)
    return len(v)-len(v.lstrip("0")), proposal(v)


def due(program, family, z):
    """Exclusive clock slot for a label, given in ordinary ticks."""
    i, _ = decode(z)
    k = family.rank(i)
    if k+2 > 4*len(z):
        return None
    size = 2 << k
    delay = size-(body(family.tape(i))+1) % size+(1 << k)
    return panel(program).P*((mark(z) << (4*len(z)))+delay)


def west(program, family, z, u):
    i, h = decode(z)
    tape = family.tape(i)
    q = panel(program)
    d = body(tape)+(body(written(program, h)) << (3*len(tape)))-body(h)
    left = -2*(q.P*(body(tape)+1)+1)-u
    right = len(q.header)-1+u
    return left+d*(right-left+1)


def site(program, family, u):
    """Absolute raw address at ordinary tick u, no actual input supplied."""
    if u < 0:
        raise ValueError("negative tick")
    q = panel(program)
    z = label(u//q.P)
    if due(program, family, z) == u:
        i, _ = decode(z)
        return u+tap(program, family.rank(i))
    z = label((u+1)//q.P)
    if due(program, family, z) == u+1:
        return west(program, family, z, u)
    return u+len(q.header)


def appointments(program, family, length):
    """All active ticks through the label length, in chronological order."""
    if length < 0:
        raise ValueError("negative label length")
    for x in range(1, 2 << length):
        z = bin(x)[3:][::-1]
        u = due(program, family, z)
        if u is not None:
            yield u, z


def replay_first(program, family, row, length):
    """Trace the smallest installed seed, including each filler tick.

    Both outer edges are followed. An unsupported interior west probe
    raises an error rather than silently extrapolating either strip.
    """
    if row.left != "0" or row.right != "0":
        raise ValueError("expected zero exteriors")
    q = panel(program)
    right = len(q.header)-1
    left = row.start
    if row.start+len(row.data)-1 != right or not row[left]:
        raise ValueError("expected the occupied strip from edge to edge")
    active = {}
    for u, z in appointments(program, family, length):
        active[u] = site(program, family, u)
        active[u-1] = site(program, family, u-1)
    if not active:
        return
    depth = max(right+1+u-x for u, x in active.items() if u % q.P == 0)
    mask = (2 << depth)-1
    x = (int(row.data, 2) << 1) & mask
    # The westernmost bit is isolated on its west side at all times.
    edge = row[left]
    for u in range(max(active)+2):
        i = active.get(u, right+u+1)
        if right+1+u-depth <= i <= right+1+u:
            bit = x >> (right+1+u-i) & 1
        elif i == left-u:
            bit = edge
        elif i < left-u or i > right+u:
            bit = 0
        else:
            raise ValueError("interior western request outside the moving strips")
        yield bit
        edge = 0 ^ (0 | edge)
        x = (x ^ ((x << 1) | (x << 2))) & mask
