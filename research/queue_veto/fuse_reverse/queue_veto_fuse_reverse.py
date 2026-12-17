"""Finite inverse checks for a Flare half and a known prefix.

A recorded panel starts at the first site outside the guaranteed
western medium. Consecutive entries run *backward* in physical time.
No chosen inverse branch is used to conclude a bit is forced.
"""

from itertools import product

from research.compass_queue.flare.compass_queue_flare import bit


def bare(p, count):
    return tuple(int(bit(p+i)) for i in range(count))


def encode(values):
    return sum(x << i for i, x in enumerate(values))


def predecessors(p, prefix):
    """The four possible input words starting 32 sites west."""
    target = bare(p-31, 31)+tuple(prefix)
    for pair in product((0, 1), repeat=2):
        a, b = pair
        line = [b, a]
        for y in reversed(target):
            a, b = y ^ (a | b), a
            line.append(a)
        yield tuple(reversed(line))


def prior(p, prefix=(), width=72):
    rows = tuple(predecessors(p, prefix))
    known = []
    for column in zip(*rows):
        if len(set(column)) != 1:
            break
        known.append(column[0])
    off = next((i for i, u in enumerate(known[:31])
                if u != int(bit(p-71+i))), min(len(known), 31))
    return 32-off, (p-71+off) % 143, tuple(known[off:off+width])


def panels(value):
    """Generate the two transient paths and the common six-cycle."""
    p = 124
    z = (value,)+bare(86, 21 if value else 70)
    for _ in range(13):
        d, q, y = prior(p, z, 33 if value else 72)
        yield p, len(z), encode(z), d
        p, z = q, y


def weights():
    loss = [prior(p)[0] for p in range(143)]
    fare = [0]*143
    for _ in range(144):
        new = [max(0, 3*d-26+fare[(p-39-d) % 143]) for p, d in enumerate(loss)]
        if new == fare:
            return loss, fare
        fare = new
    raise ArithmeticError("the inverse potential did not converge")


if __name__ == "__main__":
    for value in (1, 0):
        for p, n, u, d in panels(value):
            print(value, p, n, hex(u), d)
    loss, fare = weights()
    print("Maximum one-step retreat", max(loss))
    print("Maximum potential", max(fare))


def scheduled(value, time):
    """Prepare a local contact at a *supplied* tick, with no queue."""
    from research.general.rule30.rule30 import Row

    if time < 0:
        raise ValueError("negative tick")
    site = 123+39*time
    phase = 124
    prefix = (int(value),)+bare(86, 70)
    start = site
    for _ in range(time):
        prefix = next(predecessors(phase, prefix))
        start -= 32
        phase -= 71
    return Row("".join(map(str, prefix)), start,
               "".join(bit(phase-1-i) for i in range(143)), "0")
