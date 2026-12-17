"""Regenerate finite Rule 30 certificates used by the Flare and Drum proofs."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.compass_queue.flare.compass_queue_flare import PATTERN

DRUM_ROWS = (7185, 1594, 2891, 2425, 3855, 401, 4859)


@dataclass(frozen=True)
class Plate:
    period: int
    drift: int
    east: int
    bits: int

    def at(self, phase):
        return self.bits >> (phase % self.period) & 1

    def possible(self, i, x):
        """Updating the two intact rays tests the next bit and the next OR."""
        a, b = self.at(i), self.at(i+self.east)
        return (self.at(i-self.east) or x & 1 == a) and bool(x & 3) == (a | b)


FLARE = Plate(143, 40, 1, PATTERN)
DRUM = Plate(91, 1, 35, sum(
    (DRUM_ROWS[t % 7] >> ((t+3+t//7) % 13) & 1) << t for t in range(91)))


def hop(x):
    return x ^ (x >> 1 | x >> 2)


def predecessor(x, width, extra):
    """Unique old word with given high pair and given image of its low bits."""
    y = extra
    for j in reversed(range(width)):
        y = (y << 1) | ((x >> j & 1) ^ bool(y & 3))
    return y


def eliminate(plate, limit):
    """Keep words with both a possible predecessor and a possible successor."""
    phases = range(plate.period)
    live = [{x for x in range(4) if plate.possible(i, x)} for i in phases]
    why = {(i, 2, x): "B" for i in phases for x in range(4) if x not in live[i]}
    for width in range(2, limit+1):
        top = 1 << width
        while True:
            leads, follows = ([set() for _ in phases] for _ in range(2))
            for i in phases:
                j = (i+plate.drift) % plate.period
                for x in live[i]:
                    for y in range(x, 4*top, top):
                        nxt = hop(y) % top
                        if nxt in live[j]:
                            leads[i].add(x)
                            follows[j].add(nxt)
            both = [leads[i] & follows[i] for i in phases]
            if both == live:
                break
            for i in phases:
                for x in live[i] - both[i]:
                    why[i, width, x] = (("F" if x not in leads[i] else "") +
                                        ("P" if x not in follows[i] else ""))
            live = both
        live = [row | {x+top for x in row} for row in live]
    return why


@dataclass(frozen=True)
class Node:
    key: tuple
    rule: str
    before: int
    after: int
    size: int
    children: tuple


def certificate(plate, limit):
    """Extract only the dependencies of the claimed next-ray exclusions."""
    why = eliminate(plate, limit)

    @cache
    def shorter(i, w, x):
        if (i, w, x) in why:
            return visit(i, w, x)
        if w <= 2:
            raise AssertionError("missing exclusion")
        return shorter(i, w-1, x % (1 << (w-1)))

    @cache
    def visit(i, w, x):
        key = (i, w, x)
        top = 1 << w

        def make(rule, children):
            kids = tuple(children)
            return Node(key, rule, max(n.before for n in kids)+(rule == "P"),
                        max(n.after for n in kids)+(rule == "F"),
                        1+sum(n.size for n in kids), kids)

        if key not in why:
            if w >= limit:
                raise ValueError("width does not suffice")
            return make("S", (visit(i, w+1, x+top*b) for b in range(2)))
        choices = []
        for rule in why[key]:
            if rule == "B":
                return Node(key, rule, 0, 1, 1, ())
            if rule == "F":
                j = (i+plate.drift) % plate.period
                choices.append(make(rule, (shorter(j, w, hop(x+b*top) % top)
                                           for b in range(4))))
            if rule == "P":
                j = (i-plate.drift) % plate.period
                choices.append(make(rule, (shorter(j, w, predecessor(x, w, b) % top)
                                           for b in range(4))))
        return min(choices, key=lambda n: (n.before+n.after, n.size))

    return tuple(visit(i, 1, 1-plate.at(i)) for i in range(plate.period))


def pack(roots):
    """Serialize the graph in child-first order for the Lean kernel checker."""
    ids, records = {}, []

    def add(node):
        if node.key in ids:
            return ids[node.key]
        i, w, x = node.key
        if not (i < 256 and w <= 24 and max(node.before, node.after) < 32):
            raise ValueError("record field overflow")
        bits = (i | w << 8 | node.before << 13 | node.after << 18 |
                x << 23 | "BSFP".index(node.rule) << 47)
        for b, child in enumerate(node.children):
            bits |= add(child) << (49+11*b)
            if node.rule == "P":
                bits |= (predecessor(x, w, b) % (1 << w)) << (93+24*b)
        j = len(records)
        if j >= 2048:
            raise ValueError("too many records")
        ids[node.key] = j
        records.append(bits)
        return j

    index = sum(add(n) << (11*i) for i, n in enumerate(roots))
    return sum(z << (192*j) for j, z in enumerate(records)), index, len(records)


def positions(plate, width, flip=False):
    return {sum((plate.at(i+plate.drift*k) ^ flip) << k for k in range(width))
            for i in range(plate.period)}


def separator():
    normal = {v % 1071 for v in positions(FLARE, 16)}
    inverse = {v % 1071 for v in positions(FLARE, 16, True)}
    if normal & inverse:
        raise AssertionError("complement collision")
    return sum(1 << i for i in inverse)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--constants", action="store_true")
    args = parser.parse_args()
    for name, medium, width in (("flare", FLARE, 24), ("drum", DRUM, 18)):
        roots = certificate(medium, width)
        book, index, count = pack(roots)
        print(name, count, "records, trim", max(r.before for r in roots),
              "and", max(r.after for r in roots))
        if args.constants:
            print(f"private def {name}Book : Nat := {book:#x}")
            print(f"private def {name}Roots : Nat := {index:#x}")
    if args.constants:
        print(f"private def table : Nat := {separator():#x}")
