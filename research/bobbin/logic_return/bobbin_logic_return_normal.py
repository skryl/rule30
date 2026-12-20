"""Finite witnesses for uniqueness of a normalized Bobbin word.

The tests below use hypothetical phase histories to distinguish actions.
They do not add controls to an execution of the source.
"""

from argparse import ArgumentParser
from collections import deque
from itertools import product

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import PUT, send


def moved(p, w):
    return tuple((p+i) % 5 for i in w)


def witness(w, d, budget=1000):
    """Seek a path erasing all of w while a competing first d survives.

    Keep one leading digit of the competing word. Discarding the rest
    can lose a witness. A returned path works for any competing tail.
    The budget limits the number of relative words visited.
    """
    if not w or w[0] == d or budget <= 0:
        return None
    root = moved(-d, w)
    queue = deque([(root, d, ())])
    seen = {root}
    while queue and budget:
        v, a, history = queue.popleft()
        budget -= 1
        for c in (0, 1, 2, 4):
            path = history + ((c-a) % 5,)
            out = send(0, moved(c, v)).ones
            if not out:
                return path
            b = PUT[c][0]
            if out[0] == b:
                continue
            child = moved(-b, out)
            if child not in seen:
                queue.append((child, b, path))
                seen.add(child)
    return None


def verify(w, d, history):
    """Recompute the two whole words independently of the search."""
    if not history:
        return False
    p, *s = history
    x, y = moved(p, w), moved(p, (d,))
    for i in s:
        x, y = send(i, x).ones, send(i, y).ones
    return not send(0, x).ones and bool(send(0, y).ones)


def tests(w, budget=1000):
    """One test per suffix and wrong first letter as in Normal.Clear."""
    for i, digit in enumerate(w):
        for d in range(5):
            if d != digit:
                path = witness(w[i:], d, budget)
                yield i, d, path


def survey(limit, budget=1000):
    """Shift the wrong first digit to zero, requiring four leading cases."""
    if limit < 0:
        raise ValueError("expected a nonnegative length")
    count = good = longest = 0
    for n in range(limit):
        for tail in product(range(5), repeat=n):
            for d in range(1, 5):
                w = (d, *tail)
                path = witness(w, 0, budget)
                count += 1
                if path:
                    if not verify(w, 0, path):
                        raise AssertionError((w, path))
                    good += 1
                    longest = max(longest, len(path))
    return count, good, longest


def table():
    """Reproduce the 22 tests and four byte rows in the Lean checker."""
    words = [(i, *t) for i in range(1, 5)
             for t in product(range(5), repeat=3)]
    paths = {witness(w, 0) for w in words}
    wins = {s: {w for w in words if verify(w, 0, s)} for s in paths}
    remaining = set(words)
    probes = []
    while remaining:
        s = max(paths, key=lambda t: (len(wins[t] & remaining), -len(t), t))
        if not (wins[s] & remaining):
            raise AssertionError("incomplete witness set")
        probes.append(s)
        remaining -= wins[s]
    rows = [0]*4
    for j, w in enumerate(words):
        index = next(i for i, s in enumerate(probes) if w in wins[s])
        rows[j//125] += index << (8*(j % 125))
    return probes, rows


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', default='31430')
    parser.add_argument('--limit', type=int)
    parser.add_argument('--table', action='store_true')
    parser.add_argument('--budget', type=int, default=1000)
    args = parser.parse_args()
    if args.table:
        probes, rows = table()
        print([list(s) for s in probes])
        for i, row in enumerate(rows, 1):
            print(f'  | {i} => {hex(row)}')
        return
    if args.limit is not None:
        count, good, longest = survey(args.limit, args.budget)
        print(f"{good}/{count} tests succeeded. Longest history {longest}.")
        return
    if set(args.word)-set('01234'):
        parser.error("expected digits 0 through 4")
    state = send(0, tuple(map(int, args.word)))
    print(f"Cursor {state.write}, normalized word {''.join(map(str, state.ones))}")
    for i, d, path in tests(state.ones, args.budget):
        if path:
            if not verify(state.ones[i:], d, path):
                raise AssertionError((i, d, path))
            result = ''.join(map(str, path))
        else:
            result = 'inconclusive'
        print(f"Offset {i}, alternative {d}, test {result}")


if __name__ == '__main__':
    main()
