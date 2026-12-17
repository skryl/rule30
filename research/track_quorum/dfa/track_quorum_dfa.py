"""Exhaustive first-hit detector checks on the genuine shared time column.

Each waiting state has a route to a non-waiting state. Choose a first
step on one shortest route. Sorting states by distance makes these chosen
edges point strictly down, towards the exit 0. The other edge can target
any waiting state. Replacing a second exit by a waiting edge only makes
it easier to stay in the waiting region. This covers smaller machines
by padding with extra states that point down.

For each tree of chosen edges, one big integer per state packs the
remaining assignments. Bit k in state i records whether assignment k
can wait through the current suffix when starting in i.
"""

from argparse import ArgumentParser
from itertools import product
from math import factorial

from research.track_quorum.overview.track_quorum import rows


def trees(states):
    return product(*(range(i) for i in range(1, states + 1)))


def signature(parents, root=0):
    """Rooted unordered tree. Relabeling preserves the full search."""
    return tuple(sorted(signature(parents, i) for i, p in enumerate(parents, 1)
                        if p == root))


def representatives(states):
    seen = set()
    for parents in trees(states):
        shape = signature(parents)
        if shape not in seen:
            seen.add(shape)
            yield parents


def masks(states):
    """Digit i in base 2n is n * descending symbol + free destination − 1."""
    radix = 2 * states
    width = radix**states
    full = (1 << width) - 1
    groups = []
    for i in range(states):
        step = radix**i
        chunk = (1 << step) - 1
        # Concatenate by doubling. The final block may extend past the
        # highest valid assignment and is clipped before use.
        size = radix * step
        while size < width:
            chunk |= chunk << size
            size *= 2
        chunk &= full
        low = sum(chunk << (j * step) for j in range(states))
        high = full ^ low
        down_zero = tuple(chunk << (j * step) for j in range(states))
        down_one = tuple(m << (states * step) for m in down_zero)
        groups.append(((low, *down_one), (high, *down_zero)))
    return full, groups


def viable(word, parents, tables):
    """Return shortest killing suffix length and remaining start masks."""
    full, groups = tables
    steps = 0
    starts = [0] + [full] * len(parents)
    for bit in reversed(word):
        steps += 1
        result = [0]
        for p, transitions in zip(parents, groups):
            m = transitions[bit]
            v = starts[p] & m[0]
            for j in range(1, len(starts)):
                v |= starts[j] & m[j]
            result.append(v)
        starts = result
        if not any(starts):
            break
    return steps, starts


def edges(parents, assignment):
    """Scalar transition table, for checking the packed assignment index."""
    n = len(parents)
    table = [(0, 0)]
    for p in parents:
        assignment, digit = divmod(assignment, 2 * n)
        b, j = divmod(digit, n)
        table.append((p, j + 1) if b == 0 else (j + 1, p))
    return table


def escapes(word, table, q):
    for bit in word:
        q = table[q][bit]
        if q == 0:
            return True
    return False


def exhaustive(word, states=5, quotient=True):
    if states < 1 or any(b not in (0, 1) for b in word):
        raise ValueError("positive waiting-state count and binary word required")
    tables = masks(states)
    shapes = representatives if quotient else trees
    result = {}
    for p in shapes(states):
        steps, surviving = viable(word, p, tables)
        if any(surviving):
            q = next(i for i, v in enumerate(surviving) if v)
            code = (surviving[q] & -surviving[q]).bit_length() - 1
            table = edges(p, code)
            assert not escapes(word, table, q)
            return result, (table, q)
        result[p] = steps
    return result, None


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--states", type=int, choices=range(1, 7), default=5)
    parser.add_argument("--start", type=int, default=412)
    parser.add_argument("--stop", type=int, default=584, help="exclusive")
    parser.add_argument("--all-labels", action="store_true")
    args = parser.parse_args()
    if not 0 <= args.start < args.stop:
        parser.error("require 0 <= start < stop")
    word = list(rows(0, 1, args.stop))[args.start:]
    result, witness = exhaustive(word, args.states, not args.all_labels)
    if witness:
        print("survivor", witness)
        return
    print(f"All {args.states}-state waiting paths exit over "
          f"ticks {args.stop - max(result.values())} through {args.stop - 1}.")
    print(f"Checked {len(result)} trees of {factorial(args.states)} labelings "
          f"and {(2 * args.states)**args.states:,} assignments per tree.")


if __name__ == "__main__":
    main()
