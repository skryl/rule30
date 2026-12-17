"""Independent finite check of Sentinel's first unequal binary age digit."""

from itertools import combinations, product

from research.copper_guard.fork import copper_guard_fork as fork
from research.copper_guard.sentinel.copper_guard_sentinel import guard, program
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program


def positions(n):
    """Ranks of the literal bits on an n-symbol echo input."""
    if n < 0:
        raise ValueError("negative length")
    return tuple(32+48*i for i in range(n))


def check(bound=7):
    """Every distinct pair of equal-length inputs up through the bound."""
    if bound < 0:
        raise ValueError("negative bound")
    echo = Program(("1",))
    q = program(echo)
    count = 0
    for n in range(bound+1):
        ranks = positions(n)
        ages = {}
        for bits in product("01", repeat=n):
            w = "".join(bits)
            v = fork.request(q, guard(w), 1)
            ages[w] = age(0, v)
            if ages[w]-ages["0"*n] != sum(int(b) << k for b, k in zip(bits, ranks)):
                raise AssertionError("literal age decomposition failed")
            states = list(echo.states(w, n))
            if states[-1][1] != "1"*w.count("1"):
                raise AssertionError("echo did not regenerate each one")
        for x, y in combinations(ages, 2):
            d = ages[y]-ages[x]
            first = next(i for i in range(n) if x[i] != y[i])
            if d & -d != 1 << ranks[first]:
                raise AssertionError("unexpected first differing rank")
            count += 1
    return count


if __name__ == "__main__":
    print("echo pairs", check())
