"""Independent command replay and small moving-rank calibration for Quartet."""
from itertools import product

from research.copper.chant.copper_chant import age, latch, signals
from research.copper.unison.copper_unison import cut
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode


def tape(h, x, y):
    r = 1 << h
    return encode("0"*(2*r) + str(x) + "0"*(8*r-1) + str(y) + "0"*(r-1))


def command(h, n):
    return 440*((1 << h)-1) + 1170 + 840*n


def replay(h, n, x, y):
    k = command(h, n)
    u = tape(h, x, y)
    states = list(latch("110").program.states(u, k+840))
    head = int(states[k][1][0])
    if head != (not (x or y)) or states[k] != states[k+840]:
        raise AssertionError((x, y, states[k]))
    if len(states[k][1]) > 82:
        raise AssertionError("late reserve")
    marks = tuple(signals(w[0] for phase, w in states))
    if head:
        first = 440*(1 << h)
        if tuple(j for j in marks if j >= first+20) != tuple(range(first+20, k+841, 40)):
            raise AssertionError("regenerated triples")
        times = [age(k+i, states[k+i][1])-age(0, u) for i in (0, 1, 10, 11)]
        for date in (4096 << k, 4100 << k):
            if not times[0] < date < times[1] or not times[2] < 259*date+331 < times[3]:
                raise AssertionError("timing")
    elif marks or states[k] != states[k+168]:
        raise AssertionError("quiet source")
    return head, len(states[k][1])


def calibration(f, k, r, s):
    """Return one origin and one odd rate. No input bits are supplied."""
    if not 0 <= r < s <= k:
        raise ValueError("rank order")
    u, v, half = 1 << r, 1 << s, 1 << k

    def cross(g, step, depth, start):
        ref = g(start)
        return cut(lambda t: g(t) ^ ref, depth, start, step)

    i = cross(lambda t: f(t) ^ f(t+half), u, k-r, 0)
    j = cross(lambda t: f(t) ^ f(t+u), v, k-s, i)
    a, b, c, d = f(j), f(j+u), f(j+v), f(j+u+v)
    if (a ^ b) == (c ^ d):
        raise AssertionError("mixed difference")
    reverse = a == c
    rate = (4*half-1 if reverse else 1) + (2*half//u if b ^ c else 0)
    origin = j + (u+v if reverse else 0) + (0 if (d if reverse else a) else 2*half)
    return origin, rate


if __name__ == "__main__":
    for x, y in product((0, 1), repeat=2):
        print(x, y, "head, queue length at command", command(2, 1), replay(2, 1, x, y))
