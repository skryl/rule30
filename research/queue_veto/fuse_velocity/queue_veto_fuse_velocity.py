"""Replay the variable-width Flare speed certificate.

Rebuild the Lean table using only prefix widths and the proposed two
classes of vertices.  Recover phases and literal symbols from prefix
order.  Recover edges from direct Rule 30 inversion and potentials by
longest-path relaxation.  The Lean proof uses forward evaluation and
does not import the output of this program.
"""

from research import REPO_ROOT
import re
from bisect import bisect_right
from pathlib import Path

from research.queue_veto.fuse_reverse.queue_veto_fuse_reverse import predecessors
from research.queue_veto.fuse_splice.queue_veto_fuse_splice import MEDIUM

SIZE = 6829
SLOW = 4096
FILENAME = "QueueVetoFuseTrackVelocityBook.lean"


def saved():
    source = (REPO_ROOT/"Rule30"/FILENAME).read_text()
    groups = [int(w, 16) for w in re.findall(r"0x[0-9a-f]+", source)]
    return [(groups[i//128] >> (256*(i % 128))) % 2**256 for i in range(SIZE)]


def layout(records):
    return [((r >> 8) % 64, bool((r >> 26) & 1)) for r in records]


def prefixes(shapes):
    """Leading bit differs from Flare. Remaining bits sorted as a binary fraction."""
    start = 0
    bounds, states = [], []
    for n, _ in shapes:
        p, z = divmod(start, 2**52)
        unit = 1 << (53-n)
        if start % unit:
            raise ValueError("misaligned prefix")
        w = bytes([1-MEDIUM[p]]+[(z >> (52-i)) & 1 for i in range(1, n)])
        bounds.append(start)
        states.append((p, w))
        start += unit
    if start != 143*2**52:
        raise ValueError("incomplete prefix cover")
    return bounds, states


def number(symbols):
    value = 0
    for bit in symbols:
        value = 2*value+bit
    return value


def vertex(bounds, p, w):
    if w[0] == MEDIUM[p]:
        raise ValueError("not a disagreement")
    u = w[1:53]
    address = (p << 52)+(number(u) << (52-len(u)))
    return bisect_right(bounds, address)-1


def links(bounds, states, p, w):
    for raw in predecessors(p, w):
        off = next(i for i, bit in enumerate(raw) if bit != MEDIUM[(p-71+i) % 143])
        q, prefix = (p-71+off) % 143, bytes(raw[off:])
        j = vertex(bounds, q, prefix)
        r, head = states[j]
        tail = prefix[len(head):]
        if q != r or not prefix.startswith(head) or len(tail) > 31:
            raise ValueError("ambiguous inverse")
        yield j, 32-off, number(tail)


def rebuild(shapes):
    bounds, states = prefixes(shapes)
    graph = [tuple(links(bounds, states, *state)) for state in states]
    costs = [0]*len(states)
    for _ in range(len(states)):
        changed = False
        for i, edges in enumerate(graph):
            for j, d, _ in edges:
                if shapes[i][1]:
                    if not shapes[j][1]:
                        continue
                    toll = d
                else:
                    if shapes[j][1]:
                        raise ValueError("slow to fast transition")
                    toll = 26-3*d
                if costs[i] < costs[j]+toll:
                    costs[i] = costs[j]+toll
                    changed = True
        if not changed:
            break
    else:
        raise ValueError("positive cost cycle")
    for i, (p, w) in enumerate(states):
        n, slow = shapes[i]
        charge = costs[i]+SLOW*slow
        code = p+(n << 8)+(charge << 14)+(number(w) << 27)
        for k, (j, _, tail) in enumerate(graph[i]):
            code += (j+(tail << 13)) << (80+44*k)
        yield code


if __name__ == "__main__":
    rows = saved()
    if list(rebuild(layout(rows))) != rows:
        raise ArithmeticError("certificate mismatch")
    print("Verified", len(rows), "prefixes and", 4*len(rows), "inverse links.")
