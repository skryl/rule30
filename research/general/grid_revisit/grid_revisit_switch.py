"""Four-state conditional bytecode for the stationary Quart register."""

from functools import lru_cache
from itertools import permutations

from research.general.grid_revisit.grid_revisit_quart import Job


IDENTITY = (0, 1, 2, 3)


def _then(first, second):
    return tuple(second[x] for x in first)


def _operations():
    for order in permutations(IDENTITY):
        pre = tuple(order.index(i) for i in IDENTITY)
        for end in IDENTITY:
            post = (*order, end)
            yield _then(pre, post[1:]), pre, post


@lru_cache(maxsize=1)
def _catalog():
    """Breadth first search over the 256 active transformations."""
    ops = list(_operations())
    paths = {IDENTITY: ()}
    frontier = [IDENTITY]
    for _ in range(3):
        following = []
        for f in frontier:
            for action, pre, post in ops:
                g = _then(f, action)
                if g not in paths:
                    paths[g] = (*paths[f], (pre, post))
                    following.append(g)
        frontier = following
    if len(paths) != 256:
        raise AssertionError("catalog incomplete")
    return paths


def conditional(bit, table):
    """Apply table for bit=1 and the identity otherwise, in four jobs."""
    jobs = []
    carry = (*IDENTITY, 0)
    wire = 0
    for pre, post in _catalog()[tuple(table)]:
        jobs.append(Job(str(wire), table=_then(carry, pre)))
        carry = post
        wire = int(bit)
    jobs.append(Job(str(wire), table=carry))
    while len(jobs) < 4:
        jobs.append(Job("0"))
    return tuple(jobs)


def switch(bit, on_zero, on_one):
    """Select a full state transformation with at most six copied literals."""
    return conditional(not bit, on_zero) + conditional(bit, on_one)


def _pack(xs):
    return sum(x << (2*i) for i, x in enumerate(xs))


def certificate():
    """256 packed 44-bit programs, in input-table order, for the Lean checker."""
    code = 0
    for f in _catalog():
        for i, a in enumerate(conditional(1, f)):
            program = _pack(a.table) + (int(a.word) << 10)
            code |= program << (44*_pack(f) + 11*i)
    return code


if __name__ == "__main__":
    print(hex(certificate()))
