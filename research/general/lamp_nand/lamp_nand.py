"""Stationary transfers on the unedited Quick register.

Replay actual Rule 30 cells, check the two stored Lean certificates or
reconstruct their prefix graphs. Site 1 is the lowest bit of the word.
"""
import argparse
import re

from research import REPO_ROOT
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed
from research.quick_library.steer_picket_vault.quick_library_steer_picket_vault import (
    child, children, definitions, numbers,
)
from research.quick_library.steer_standby_tap_bound.quick_library_steer_standby_tap_bound import (
    ceiling,
)

BOUND = (150, 144)
DEPTH = (56, 49)
FILES = ("LampNandRanks", "LampNandHigh")


def source(x):
    """Return the value actually transferred, or None on other rounds."""
    if x & 31 == 19:
        return 0
    if x & 15 == 11:
        return 1
    return None


def evolve(t, x):
    return ((x << 1) | (t % 8 != 7)) ^ (x | x >> 1)


def replay(word, rounds, backend="auto"):
    """All-tick readouts on one unedited cone, cross-checked against word evolution."""
    if rounds < 1:
        raise ValueError("expected a positive number of rounds")
    _, rows = orbits.sample(seed(word), ((t, -1, 7) for t in range(8*rounds+1)), backend)
    events = []
    x = word
    for t, cells in enumerate(rows):
        if cells[1] != str(int(t % 8 != 7)) or cells[2:] != f"{x & 31:05b}"[::-1]:
            raise ValueError(("incorrect physical prefix", t))
        if t % 8 == 0:
            value = source(x)
            if t < 8*rounds and value is not None:
                events.append((t//8, value))
                if (int(rows[t+4][3]) != value or rows[t+6][:3] != "111"
                        or rows[t+7][1:4] != f"00{value}"
                        or rows[t+8][2:4] != str(value)*2):
                    raise ValueError(("transfer did not reach the gate", t))
        if (cells[1:4] == "000") != (t % 8 == 7 and value == 0):
            raise ValueError(("incorrect 000 report", t))
        if (cells[2:6] == "1101") != (t % 8 == 0 and value == 1):
            raise ValueError(("incorrect 1101 report", t))
        x = evolve(t, x)
    return events


def comparison(word, i, site=4, backend="auto"):
    """A separate one-cell comparison, at the source or the captured copy.

    The source toggle is decisive for a zero transfer. A source toggle
    for a one transfer need not change the gate when site 5 is zero.
    """
    if i < 0 or site not in (2, 4):
        raise ValueError("pick a nonnegative round and site 2 or 4")
    t = 8*i
    edit = (t if site == 4 else t+4, site)
    _, rows = orbits.sample(seed(word), [(t+d, -1, 7) for d in (0, 4, 6, 7, 8)],
                            backend, flip=edit)
    value = source(int(rows[0][2:][::-1], 2))
    if value is None or (site == 4 and value != 0):
        raise ValueError("comparison is outside the guaranteed cases")
    target = 1-value
    if (int(rows[1][3]) != (target if site == 4 else value) or rows[2][:3] != "111"
            or rows[3][1:4] != f"00{target}" or rows[4][2:4] != str(target)*2):
        raise ValueError("comparison did not reverse the gate")
    return target


def quiet(bit, x):
    return x & 7 in (0, 3, 7) and source(x) != bit


def step(t, x, width):
    return evolve(t, x) & ((1 << width)-1)


# Adapt the finite graph search in quick_library_steer_standby_tap_bound
# to the eight-tick clock and each of the two transfer predicates.
def leaves(bit):
    """Prune transient vertices, lifting the remaining graph one site at a time."""
    live = [set() for _ in range(8)]
    live[0] = {x for x in range(32) if quiet(bit, x)}
    for t in range(7):
        live[t+1] = {step(t, x | (b << 5), 5) for x in live[t] for b in (0, 1)}
    for k in range(5, DEPTH[bit]+1):
        if k > 5:
            live = [s | {x | (1 << (k-1)) for x in s} for s in live]
        vertices = {(t, x) for t in range(8) for x in live[t]}
        out = {q: set() for q in vertices}
        inc = {q: set() for q in vertices}
        for t, x in vertices:
            j = (t+1) % 8
            for b in (0, 1):
                y = step(t, x | (b << k), k)
                if y in live[j]:
                    out[t, x].add((j, y))
                    inc[j, y].add((t, x))
        while True:
            remove = {q for q in vertices if not inc[q] or not out[q]}
            if not remove:
                break
            for q in remove:
                for y in out[q]:
                    inc[y].discard(q)
                for y in inc[q]:
                    out[y].discard(q)
            yield from ((i, k, x) for i, x in remove)
            vertices -= remove
        if not vertices:
            return
        live = [set() for _ in range(8)]
        for i, x in vertices:
            live[i].add(x)
    raise ValueError("unresolved cycle")


def graph(words):
    """Join all compatible prefixes, including edges to shorter and longer leaves."""
    tree = {q: True for q in words}
    for t, k, x in words:
        while k:
            k -= 1
            x &= (1 << k)-1
            if (t, k, x) in tree:
                break
            tree[t, k, x] = False

    def children(t, k, x):
        kind = tree.get((t, k, x))
        if kind:
            yield t, k, x
        elif kind is False:
            yield from children(t, k+1, x)
            yield from children(t, k+1, x | (1 << k))

    def find(t, k, x):
        for i in range(k):
            q = t, i, x & ((1 << i)-1)
            if tree.get(q):
                yield q
                return
        yield from children(t, k, x)

    out = {}
    for t, k, x in words:
        # A final 1 masks the missing site. Otherwise the last output is free.
        n = k-1+(x >> (k-1))
        out[t, k, x] = list(find((t+1) % 8, n, step(t, x, n)))
    return out


def verify(bit, trees):
    """Check every outgoing prefix, independently of the search graph."""
    if len(trees) != 8:
        raise ValueError("phase count")
    for x in range(32):
        branch = trees[0]
        for i in range(5):
            branch = child(branch, x >> i & 1)
        for n in numbers(branch):
            if quiet(bit, x):
                if not (3 <= n <= 2*BOUND[bit]+1 and n % 2):
                    raise ValueError("bad initial rank")
            elif n != 1:
                raise ValueError("bad terminal rank")

    for t, tree in enumerate(trees):
        if t and any(n < 2 or n % 2 for n in numbers(tree)):
            raise ValueError("bad interior rank")

        def prove(a, b, left, center):
            if isinstance(a, int):
                if a == 1:
                    return
                if center:
                    b = child(b, left ^ 1)
                if max(numbers(b)) > a-int(t == 0):
                    raise ValueError(("bad rank step", t, a))
                return
            for right in (0, 1):
                prove(a[right], child(b, left ^ (center | right)), center, right)

        for c in (0, 1):
            prove(child(tree, c), trees[(t+1) % 8], int(t != 7), c)
    return tuple(sum(1 for _ in numbers(t)) for t in trees)


def collapse(trees):
    """Merge identical neighboring leaves when the shortened prefix suffices."""
    result = []
    for t in range(8):
        def lane(a, b, left, center):
            if isinstance(a, int):
                return a
            lo, hi = (lane(a[v], child(b, left ^ (center | v)), center, v) for v in (0, 1))
            if lo == hi and isinstance(lo, int):
                if t == 0 and lo == 1:
                    return 1
                nxt = child(b, left ^ 1) if center else b
                if max(numbers(nxt)) <= lo-int(t == 0):
                    return lo
            return lo, hi

        result.append(tuple(lane(trees[t][v], trees[(t+1) % 8], int(t != 7), v)
                            for v in (0, 1)))
    return result


def shrink(bit, trees, t):
    """Coalesce siblings using both incoming upper and outgoing lower bounds."""
    incoming, target = trees[(t-1) % 8], trees[(t+1) % 8]
    caps = {}

    def gather(a, b, left, center, k, x):
        # The known k bits of the image form the prefix x in the current tree.
        if isinstance(a, int):
            if a == 1:
                return
            if center and not isinstance(b, int):
                x |= (left ^ 1) << k
                k += 1
            caps[k, x] = min(caps.get((k, x), 1024), a-int(t == 1))
            return
        for r in (0, 1):
            v = left ^ (center | r)
            if isinstance(b, int):
                gather(a[r], b, center, r, k, x)
            else:
                gather(a[r], b[v], center, r, k+1, x | (v << k))

    for v in (0, 1):
        gather(incoming[v], trees[t], int(t != 0), v, 0, 0)

    def relax(a, b, left, center, k, x, cap):
        cap = min(cap, caps.get((k, x), 1024))
        if isinstance(a, int):
            return a, cap
        lo, hi = (relax(a[r], child(b, left ^ (center | r)), center, r,
                        k+1, x | (r << k), cap) for r in (0, 1))
        limit = min(lo[1], hi[1])
        if isinstance(lo[0], int) and isinstance(hi[0], int):
            if lo[0] == hi[0] == 1:
                return 1, limit
            if lo[0] > 1 and hi[0] > 1:
                nxt = child(b, left ^ 1) if center else b
                need = ((max(numbers(nxt))+1)//2)*2+int(t == 0)
                if need <= limit:
                    return need, limit
        return (lo[0], hi[0]), limit

    upper = caps.get((0, 0), 2*BOUND[bit]+1+int(t != 0))
    trees[t] = tuple(relax(trees[t][v], target, int(t != 7), v, 1, v, upper)[0]
                     for v in (0, 1))


def generate(bit):
    """Reproduce the eight checked trees for the requested transfer value."""
    words = list(leaves(bit))
    ticks = ceiling(graph(words))
    live = {(t, x & 31) for t, k, x in words}
    levels = {v: 2*((ticks[v]+7)//8)+int(v[0] == 0) for v in words}
    del ticks, words
    for t in range(8):
        for x in range(32):
            if (t, x) not in live:
                levels[t, 5, x] = 2*BOUND[bit]+2 if t else 1

    def branch(v):
        return levels[v] if v in levels else tuple(branch(w) for w in children(v))

    trees = collapse([branch((t, 0, 0)) for t in range(8)])
    del levels
    while True:
        old = trees[:]
        for t in range(8):
            shrink(bit, trees, t)
        if trees == old:
            verify(bit, trees)
            return trees


def split_node(cap, lo, hi):
    if cap != max(lo[1], hi[1]):
        raise ValueError("incorrect subtree maximum")
    return (lo[0], hi[0]), cap


def unpack(n):
    """Decode the rankTree% numeral and validate the embedded maxima."""
    if n < 1024:
        return n, n
    z = (n-1024) >> 10
    k = z & 65535
    a = (z >> 16) & ((1 << k)-1)
    b = z >> (16+k)
    if not k or a.bit_length() != k or not b:
        raise ValueError("invalid branch encoding")
    return split_node(n & 1023, unpack(a), unpack(b))


def parse(line):
    tokens = iter(re.findall(r'\(|\)|\.node|rankTree%|0x[0-9a-f]+|[0-9]+', line))

    def read():
        if next(tokens) != '(':
            raise ValueError("missing open parenthesis")
        tag, n = next(tokens), int(next(tokens), 0)
        if tag == '.node':
            result = split_node(n, read(), read())
        elif tag == 'rankTree%':
            result = unpack(n)
        else:
            raise ValueError("unknown rank token")
        if next(tokens) != ')':
            raise ValueError("missing close parenthesis")
        return result

    result = read()
    if next(tokens, None) is not None:
        raise ValueError("trailing tokens")
    return result[0]


def stored(bit):
    """Read all eight definitions from the actual Lean source."""
    text = (REPO_ROOT / "Rule30" / (FILES[bit]+".lean")).read_text()
    data = dict(re.findall(r'^def r(\d+) : Tree := (.*)$', text, re.MULTILINE))
    return [parse(data[str(i)]) for i in range(8)]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--word", type=lambda s: int(s, 0), default=0x13)
    cli.add_argument("--rounds", type=int, default=320)
    cli.add_argument("--check", action="store_true", help="validate both Lean certificates")
    cli.add_argument("--generate", type=int, choices=(0, 1), help="rediscover one certificate")
    cli.add_argument("--lean", action="store_true", help="print the eight rank definitions")
    args = cli.parse_args()
    if args.generate is not None:
        bit = args.generate
        trees = generate(bit)
        if trees != stored(bit):
            raise ValueError("generated trees differ from the Lean file")
        if args.lean:
            print(*definitions(trees), sep="\n")
        else:
            print(f"Reproduced {sum(verify(bit, trees))} leaves for bit {bit}.")
    elif args.check:
        for bit in (0, 1):
            count = sum(verify(bit, stored(bit)))
            print(f"Verified {count} leaves for bit {bit}, at most {BOUND[bit]} quiet rounds.")
    else:
        events = replay(args.word, args.rounds)
        for bit in (0, 1):
            hits = [8*i+(7 if not bit else 0) for i, b in events if b == bit]
            print(f"Bit {bit}, {len(hits)} transfers. First ten detector ticks {hits[:10]}")


if __name__ == "__main__":
    main()
