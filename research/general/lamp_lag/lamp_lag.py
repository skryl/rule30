"""A delayed comparison across two equal writes of both register copies."""

import argparse
from dataclasses import dataclass

from research.general.lamp_loop.lamp_loop import alarm, clocked, require
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed


# Physical sites throughout. Internal nodes are (site, if one, if zero).
# This tree is used only for the separate comparison after the real replay.
PLAN = (
    4,
    (3, (5, (7, (6, 1, 2), (8, 3, 2)), (6, 3, (7, 1, 2))), 1),
    (6, (3, (5, (9, 1, 2), 1),
         (12, (8, (9, 1, (10, 1, 2)), (7, (11, 2, 4), (10, 4, 1))),
          (10, (8, 1, (11, 4, 2)), (9, (8, 1, 2), (13, 4, 2))))), 1),
)


def select(read):
    """Return the substitution site and the sequence of queries made."""
    node, path = PLAN, []
    while isinstance(node, tuple):
        site, yes, no = node
        path.append(site)
        node = yes if read(site) else no
    return node, tuple(path)


def observe(word, start, length, backend="auto", edit=None):
    """Read the actual sites −6 through 13 on each ordinary tick."""
    windows = ((t, -6, 20) for t in range(start, start+length))
    return orbits.sample(seed(word), windows, backend, flip=edit)[1]


def gate(row):
    return row[6:9] if row[6:8] == "00" else None


def find(word, earliest=0, backend="auto"):
    """Find the first qualifying preparatory round from observed gates."""
    if earliest < 0:
        raise ValueError("negative start tick")
    start = (earliest+7)//8*8
    rows = observe(word, start, 8*175+32, backend)
    for d in range(0, 8*176, 8):
        if tuple(gate(rows[d+i]) for i in (7, 15, 23, 31)) == ("001", "001", "001", "000"):
            return start+d
    raise ValueError("no qualifying start in 176 rounds")


@dataclass(frozen=True)
class Trial:
    start: int
    site: int
    queries: tuple
    earlier: int
    old: str
    written: str
    alarm_tick: int
    real_start: int
    alternate_start: int


def replay(word=3, earliest=0, backend="auto"):
    """The real and diagnostic orbits use identical unedited initial rows."""
    start = find(word, earliest, backend)
    rows = observe(word, start, 42, backend)
    site, path = select(lambda i: rows[8][6+i] == "1")
    earlier = 1 if site == 2 else 7
    old, written = (rows[t][6+site] for t in (earlier, 8))
    require(old != written, start+8, "the selected bit had not changed")
    # The sampling API returns the tick-8 row before the one substitution.
    copy = observe(word, start, 34, backend, (start+8, site))
    require(copy[:9] == rows[:9], start+8, "different histories")
    for t in range(8, 31):
        require(gate(copy[t]) == gate(rows[t]), start+t, "early gate difference")
    for t in (16, 24):
        require(rows[t][7:9] == copy[t][7:9] == "11", start+t, "high copies")
    require([t for t, row in enumerate(rows[:32]) if alarm(row)] == [31],
            start+31, "actual alarm")
    require(not any(map(alarm, copy[:32])) and gate(copy[31]) == "001",
            start+31, "comparison alarm")
    require(rows[32][7:9] == "00" and copy[32][7:9] == "11", start+32, "last copies")
    for run, nxt in ((rows, 41), (copy, 33)):
        require([t for t in range(8, nxt+1) if clocked(run[t])] == [9, 17, 25, nxt],
                start+nxt, "instruction dates")
    return Trial(start, site, path, start+earlier, old, written, start+31, start+41, start+33)


def exhaustive():
    """Use parallel truth tables for the 19 free bits of the 21-site cone."""
    lanes = 1 << 19
    mask = (1 << lanes)-1

    def column(i):
        period = 1 << i
        x = ((1 << period)-1) << period
        while 2*period < lanes:
            period *= 2
            x |= x << period
        return x

    def passes(xs):
        for t in range(8):
            if t == 7 and xs[0]:
                raise ValueError("unsafe clock edge")
            west = [mask if t != 7 else 0] + xs
            xs = [a ^ (b | c) for a, b, c in zip(west, xs, xs[1:])]
        return xs

    def high(xs):
        return xs[0] & xs[1]

    def mark(xs):
        return high(xs) & ~xs[2] & ~xs[3] & xs[4]

    x = [mask, mask] + [column(i) for i in range(19)]
    y = passes(x)
    z = passes(y)
    triples = ~mark(x) & high(y) & ~mark(y) & mark(z)
    choices = [0]*4

    def check(node, remaining):
        if isinstance(node, int):
            choices[node-1] |= remaining
            return
        site, yes, no = node
        check(yes, remaining & x[site-1])
        check(no, remaining & ~x[site-1])

    check(PLAN, triples)
    results = []
    for i, chosen in enumerate(choices):
        edited = x.copy()
        edited[i] ^= mask
        a = passes(edited)
        b = passes(a)
        good = triples & high(a) & high(b) & ~mark(b)
        if chosen & ~good:
            raise ValueError(f"invalid choice of site {i+1}")
        results.append(good)
    return triples.bit_count(), (results[0] | results[1]).bit_count(), tuple(
        c.bit_count() for c in choices)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=lambda x: int(x, 0), default=3)
    parser.add_argument("--from-tick", type=int, default=0)
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    print(replay(args.word, args.from_tick))
    if args.exhaustive:
        print("Triples, register-only successes, choices by site", exhaustive())
