"""Compare two independently encoded positive counts and drive a physical write."""

from functools import cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_age as age
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def retreat(x):
    """Move the westward cursor by one site and advance one Rule 30 tick."""
    return (x >> 2) ^ ((x >> 1) | x)


@cache
def code(a):
    if a < 0:
        raise ValueError("negative count")
    # The exponential encoding cost is intentional. Only one input is used.
    row = age.word(age.source(0), 2**(8*a))
    t = age.depth(row)//2
    skip = 2*((t % 4)//2)
    data = int(row.data, 2)
    for _ in range(skip):
        data = retreat(data)
    return data >> 1, t-skip, 4*(t//4)+2


def mask(t):
    # The rightmost bit is the selector. The reference is independent of A.
    v = 200 ^ (1 << (2*t))
    for _ in range(t):
        v = retreat(v)
    return 1 ^ ((v >> 1) & 1)


def layout(a, b, p):
    if p not in (0, 1):
        raise ValueError("binary payload required")
    west = code(a)[0]
    tick = code(b)[2]
    mark = (1 | ((p ^ mask(tick)) << 1)) << (2*tick)
    x = west ^ mark
    return Row(f"{x:b}01", -2-x.bit_length())


def replay(a, b, p, backend="auto"):
    row = layout(a, b, p)
    u = code(a)[1]
    v = code(b)[2]
    if (u < v) != (a <= b) or u == v:
        raise AssertionError(("scale", a, b, u, v))
    event = min(u, v)
    # At t+1 the result is at the previous selector. At t+2 the next
    # result is at the old source, two cells east of the new cursor.
    engine, trace = sample(row, [(t, -4-t, 5) for t in range(v+3)], backend)
    for t in range(event+1):
        target, selector, source, h, _ = map(int, trace[t])
        first = int(trace[t+1][2])
        second = int(trace[t+2][4])
        if ((target, selector) != (t % 2, 0)) != (t == event):
            raise AssertionError(("first contact", t, event, trace[t]))
        if (source, h) != (t//2 % 2, 1):
            raise AssertionError(("clock", t, trace[t]))
        if first != target ^ (selector | source):
            raise AssertionError(("first write", t, trace[t], first))
        if (first == second) != (t == event and b < a):
            raise AssertionError(("comparison write", t, trace[t], first, second))
    if source != int(b < a) or (b < a and (first, second) != (p, p)):
        raise AssertionError(("selection", a, b, p, source, first, second))
    return engine, event, source, first, second, int(trace[v+1][2]), int(trace[v+2][4])


if __name__ == "__main__":
    import argparse
    from itertools import product

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-count", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b, pin in product(range(args.max_count+1), range(args.max_count+1), range(2)):
        name, at, result, y, z, late, later = replay(a, b, pin, args.backend)
        print(f"{name}  A={a}  B={b}  P={pin}  t={at}  B<A={result}  writes={y}{z}  beacon={late}{later}")
