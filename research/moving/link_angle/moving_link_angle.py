"""Finite certificate for a supporting line of slope 41/53 on Canal.

Each rule forbids a prefix just east of the proposed line. The
verification below checks all four boundary pairs at every temporal
edge. This program has no role in the detector.
"""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.moving.link.moving_link import MEDIUM


def crest(i):
    return (41*i+52)//53


def bit(i):
    return int(MEDIUM[i % 533])


def sweep(z, n, pair):
    for j in reversed(range(n)):
        pair = 2*pair + ((z >> j & 1) ^ bool(pair & 3))
    return pair


CHUNK = [[sweep(z, 8, i) & 255 for i in range(4)] for z in range(256)]


def back(z, n, pair):
    while n >= 8:
        n -= 8
        pair = 256*pair + CHUNK[z >> n & 255][pair & 3]
    return sweep(z, n, pair)


def row(p, t):
    k = p + crest(t)-41*t
    d = crest(t+1)-crest(t)
    return (d, bit(k-1)+2*bit(k), bit(k+1), bit(k-41)+2*d*bit(k-40))


class Node(NamedTuple):
    t: int
    width: int
    z: int
    rule: int
    children: tuple[int, ...]
    before: int
    after: int


def successors(r, w, z):
    gap, left, east, right = r
    if not (left & 2) and z & 1 != east:
        return
    for i in range(2 << gap):
        x = z | i << w
        y = ((x << 1) | (left >> 1)) ^ (x | (x >> 1))
        if not gap or y & 1 == right >> 1:
            yield (y >> gap) % (1 << w)


def predecessors(r, w, z):
    gap, left, _, right = r
    y = (z << (1+gap)) | right
    for i in range(4):
        x = back(y, w+1+gap, i)
        if x & 3 == left:
            yield (x >> 2) % (1 << w)


def generate(p):
    """Split surviving words. Prune when one time direction runs out."""
    rows = [row(p, t) for t in range(53)]
    live = [{0} for _ in rows]
    reason = {}
    mask = 1
    for w in range(1, 65):
        for s in live:
            s |= {v | mask for v in s}
        mask *= 2
        change = True
        while change:
            change = False
            for k, times, step in ((1, range(52, -1, -1), 1), (2, range(53), -1)):
                for t in times:
                    a = live[(t+step) % 53]
                    q = rows[t if step == 1 else t-1]
                    f = successors if step == 1 else predecessors
                    remove = [v for v in live[t] if a.isdisjoint(f(q, w, v))]
                    if remove:
                        change = True
                        live[t].difference_update(remove)
                        for v in remove:
                            reason[t, w, v] = k
        if all(v & 1 == bit(p+1) for v in live[0]):
            break
    else:
        raise AssertionError(("unresolved", p))
    book = []

    @lru_cache(None)
    def visit(t, m, z):
        k = reason.get((t, m, z), 0)
        links = []
        before, after = int(k == 2), int(k == 1)

        def add(j, dt):
            nonlocal before, after
            links.append(j)
            old = book[j]
            before = max(before, old.before-dt)
            after = max(after, old.after+dt)

        if k == 0:
            for b in range(2):
                add(visit(t, m+1, z | b << m), 0)
        else:
            dt = 1 if k == 1 else -1
            rt = (t+dt) % 53
            f = successors if k == 1 else predecessors
            r = rows[t if k == 1 else rt]
            for x in f(r, m, z):
                h = next(u for u in range(1, m+1)
                         if (rt, u, x % (1 << u)) in reason)
                add(visit(rt, h, x % (1 << h)), dt)
        book.append(Node(t, m, z, k, tuple(links), before, after))
        return len(book)-1

    visit(0, 1, 1-bit(p+1))
    visit.cache_clear()
    return book


def edges(p, node):
    """Independent edge calculation, including the two guard cells."""
    t, w, z, k, *_ = node
    if k == 0:
        yield t, w+1, z
        yield t, w+1, z + (1 << w)
        return
    dt = 1 if k == 1 else -1
    r = t if k == 1 else t-1
    a, b = crest(r), crest(r+1)
    guard = 1+b-a

    def wall(start, stop, at):
        return sum(bit(p+i-41*at) << (i-start) for i in range(start, stop))

    left = wall(a-1, a+1, r)
    right = wall(a, b+1, r+1)
    for pair in range(4):
        if k == 1:
            old = left | (z << 2) | (pair << (2+w))
            new = old ^ ((old >> 1) | (old >> 2))
            if new % (1 << guard) != right or (guard == 1 and pair >= 2):
                # With no advance the high bit has no influence.
                continue
            q = new >> guard
        else:
            new = right | (z << guard)
            old = sweep(new, w+guard, pair)
            if old % 4 != left:
                continue
            q = old >> 2
        yield (t+dt) % 53, w, q % (1 << w)


def verify(p, book):
    if not book or not 0 <= p < 533:
        return False
    for index, node in enumerate(book):
        t, w, z, k, children, lo, hi = node
        if not (0 <= t < 53 and 1 <= w <= 64 and 0 <= z < 1 << w
                and k in (0, 1, 2) and lo >= (k == 2) and hi >= (k == 1)):
            return False
        targets = tuple(edges(p, node))
        if len(targets) != len(children):
            return False
        dt = (0, 1, -1)[k]
        for j, (slot, width, data) in zip(children, targets):
            if not 0 <= j < index:
                return False
            other = book[j]
            if not (other.t == slot and other.width <= width
                    and data % (1 << other.width) == other.z
                    and other.before <= lo+dt and other.after <= hi-dt):
                return False
    root = book[-1]
    return (root.t == 0 and root.width == 1 and root.z != bit(p+1)
            and root.before <= 263 and root.after <= 128)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phases", type=int, nargs="*")
    phases = parser.parse_args().phases or range(533)
    nodes = w = lo = hi = 0
    for p in phases:
        book = generate(p)
        if not verify(p, book):
            raise RuntimeError(f"invalid proof at phase {p}")
        nodes += len(book)
        w = max(w, max(a.width for a in book))
        lo = max(lo, book[-1].before)
        hi = max(hi, book[-1].after)
    print(f"{len(phases)} phases, {nodes} nodes, width {w}, "
          f"lookback {lo}, lookahead {hi}")


if __name__ == "__main__":
    main()
