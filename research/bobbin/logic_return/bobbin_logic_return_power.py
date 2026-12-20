"""Count finite histories for the ordinary word and for all its powers."""

from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.logic_return.bobbin_logic_return_normal import moved
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def productive(u):
    return any(r != 3 for r in u)


def ordinary(n, u):
    """A fixed word u. Shift its first child digit to zero for caching."""
    if not productive(u):
        return 0
    if n == 0:
        return 1
    v = send(0, u).ones
    return branch(n, moved(-v[0], v))


@lru_cache(maxsize=50_000)
def branch(n, v):
    return sum(ordinary(n-1, moved(i, v)) for i in range(5))


@lru_cache(maxsize=256)
def root(n):
    if n == 0:
        return 1
    return 3*root(n-1) + powers(n-1, (4,))


def powers(n, u):
    """Some repetition survives. At a nonzero jump use five copies."""
    if not productive(u):
        return 0
    if n == 0:
        return 1
    if len(u) == 1 and u[0] < 3:
        return root(n)
    if u.count(3) % 5:
        # The five children are cyclic rotations and have equal volumes.
        # Their residues are balanced, so all grandchildren are productive.
        if n <= 2:
            return 5**n
        return 5*powers(n-1, send(0, u*5).ones)
    v = send(0, u).ones
    if n == 1:
        return 4 if len(set(v)) == 1 else 5
    return sum(powers(n-1, moved(i, v)) for i in range(5))


def alive(u, s):
    for i in s:
        u = send(i, u).ones
    return productive(u)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--depth', type=int, default=8)
    args = parser.parse_args()
    if args.depth < 0:
        parser.error("expected nonnegative depth")
    print("depth  all paths  some power   one copy  ratio")
    for n in range(args.depth+1):
        s, v = ordinary(n, (0,)), root(n)
        print(f"{n:5d} {5**n:10d} {v:11d} {s:10d} {v/s:6.3f}")


if __name__ == '__main__':
    main()
