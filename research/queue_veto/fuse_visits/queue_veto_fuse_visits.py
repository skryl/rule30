"""Regenerate and replay the twenty-contact certificate for a Flare ray.

A contact means that the first deviation from a western Flare half
is exactly at the named site. Finite receiver tests weaker than this
are outside the claim.
"""

from research import REPO_ROOT
import re
from pathlib import Path

from research.queue_veto.fuse_velocity.queue_veto_fuse_velocity import SIZE, saved

BLOCK = 144
ORIGIN = 64


def edges(records):
    """Forward signed advances on inverse links, with duplicates removed."""
    graph = []
    for x in records:
        targets = {(x >> (80+44*j)) % 8192 for j in range(4)}
        graph.append(sorted((j, (x % 256+248-records[j] % 256) % 143-1)
                            for j in targets))
    return graph


def offsets(states, graph, sign):
    """Maximum correction available before and after each prefix."""
    post, pre = [0]*SIZE, [0]*SIZE
    for _ in range(SIZE):
        changed = False
        for i in states:
            for j, d in graph[i]:
                if j not in states:
                    continue
                w = sign*(d-1)
                if post[j] < post[i]-w:
                    post[j] = post[i]-w
                    changed = True
                if pre[i] < pre[j]-w:
                    pre[i] = pre[j]-w
                    changed = True
        if not changed:
            return post, pre
    raise ArithmeticError("unbounded correction")


def masks(states, graph, sign):
    """Reachable visit counts while a return to offset zero is possible."""
    post, pre = offsets(states, graph, sign)
    depth = 12 if sign == 1 else 8
    center = 1 << ORIGIN
    marks = [center]*SIZE
    repeated = sum(1 << (BLOCK*j) for j in range(depth))
    stop = repeated*center
    keep = [repeated*((1 << (ORIGIN+h+1))-1-center) for h in range(max(post)+1)]
    for _ in range(SIZE):
        changed = False
        for i in states:
            for j, d in graph[i]:
                if j not in states:
                    continue
                w = sign*(d-1)
                step = marks[j] << w if w >= 0 else marks[j] >> -w
                found = (step & keep[post[i]]) | ((step & stop) << BLOCK)
                if found >> (BLOCK*depth):
                    raise ArithmeticError("contact count exceeded")
                if found & ~marks[i]:
                    marks[i] |= found
                    changed = True
        if not changed:
            return {i: (post[i], pre[i], marks[i]) for i in states}
    raise ArithmeticError("the visit masks did not converge")


def certificate():
    rows = saved()
    graph = edges(rows)
    slow = {i for i, v in enumerate(rows) if (v >> 26) & 1}
    data = masks(set(range(SIZE))-slow, graph, 1)
    data.update(masks(slow, graph, -1))
    packed = []
    for i in range(SIZE):
        post, pre, mark = data[i]
        packed.append(post+(pre << 6)+(int(i in slow) << 12)+(mark << 13))
    return packed


def checked():
    path = REPO_ROOT/"Rule30"/"QueueVetoFuseTrackVelocityVisits.lean"
    source = path.read_text()
    groups = [(int(x, 16), int(width), int(start)) for x, width, start in re.findall(
        r"\((0x[0-9a-f]+) >>> \((\d+)\*\(i-(\d+)\)\)\)%", source)]

    def unpack(parts, size):
        out = []
        for i, (v, width, start) in enumerate(parts):
            end = parts[i+1][2] if i+1 < len(parts) else size
            out.extend((v >> (width*(j-start))) % (1 << width)
                       for j in range(start, end))
        return out

    cut = next(k for k, (_, _, start) in enumerate(groups) if k and not start)
    ids = unpack(groups[:cut], SIZE)
    dictionary = unpack(groups[cut:], max(ids)+1)
    return [dictionary[k] for k in ids]


if __name__ == "__main__":
    if certificate() != checked():
        raise ArithmeticError("visit certificate mismatch")
    print("Verified all contact masks.")
