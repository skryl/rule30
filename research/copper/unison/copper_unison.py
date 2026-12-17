"""Raw Latch replays, command overlap and dual-age bisection."""
from research.copper.chant.copper_chant import age, latch, signals


def launch(n):
    return 26+240*(n+1)


def tape(b):
    return "1010" if b else "10"


def check(payload, n, b):
    k = launch(n)
    initial = tape(b)
    states = list(latch(payload).program.states(initial, k+250))
    marks = tuple(signals(t[0] for _, t in states))
    if marks != ((26,)+tuple(range(36, k+251, 40)) if b else ()):
        raise AssertionError(("marks", marks))
    phase, w = states[k]
    if phase != 2 or w != ("1000000000" if b else "000000100000"):
        raise AssertionError(("command", phase, w))
    if states[k] != states[k+240]:
        raise AssertionError("period")
    def time(i):
        return age(k+i, states[k+i][1])-age(0, initial)

    for t in ((8323 << k)-13, (8325 << k)-45):
        if not time(0) <= t < time(1):
            raise AssertionError("command intervals")
        if b and not time(10) < 259*t+331 < time(11):
            raise AssertionError("third high")
    return marks


def cut(f, depth, start, stride=32):
    """Bisection with no monotonicity hypothesis. Require low, then high."""
    if f(start) or not f(start+(stride << depth)):
        raise ValueError("endpoints")
    for j in range(depth-1, -1, -1):
        if not f(start+(stride << j)):
            start += stride << j
    return start


if __name__ == "__main__":
    for b in (0, 1):
        print("tape", tape(b), "first third highs", check("010", 2, b)[:6])
