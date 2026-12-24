"""Replay a westbound two-cell controller and its release on ordinary Rule 30."""

from argparse import ArgumentParser
from research.coupler.stripe_splice.coupler_stripe_splice import header
from research.coupler.stripe_bank.coupler_stripe_bank import FIRST, SECOND, position
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def pair(p):
    return int(p) & 1, int(p) >> 1


def low(program):
    """The western two inputs for each tick of a pass."""
    yield 1, 1
    for p in program:
        u, v = pair(p)
        yield u ^ v, v
        yield u | v, u | v


def bank(program, old=1, m=0, latch=False):
    """Construct a finite bank by inverse triangular sweeps."""
    if m < 0 or old not in (0, 1) or set(program)-set("0123"):
        raise ValueError("expected a nonnegative count, binary old bit and digits 0 to 3")
    y = list(map(int, "01"+header(m)[:-(2+int(latch))]))
    for u, v in reversed(list(low(program))):
        x = [0]*len(y)+[u, v]
        for i in reversed(range(len(y))):
            x[i] = y[i] ^ (x[i+1] | x[i+2])
        y = x
    return "".join(map(str, y+[int(old), 1]))


def short(word, limit=16):
    """Return a verified exponent for spacing 6*2**d if found."""
    if limit < 2:
        raise ValueError("need at least two bits for the packet separation")
    start = x = int("1"+binary(word)[::-1], 2)
    for d in range(limit+1):
        for _ in range(2 if d == 0 else 1 << d):
            x ^= (x >> 1) | (x >> 2)
        if d >= 2 and x == start:
            return d
    raise ValueError("no short return found within the selected test budget")


def seed(word, d, a, b):
    """Insert exactly two disjoint 32-cell address packets."""
    if min(a, b) < 0 or d < 2:
        raise ValueError("invalid address or spacing")
    data = word+"1"
    start = 10-len(word)
    for n, packet in sorted([(2*a, FIRST), (2*b+1, SECOND)]):
        j = position(d, n)-start
        if j < len(data):
            raise AssertionError("packet overlap")
        data = data.ljust(j, "0")+packet
    return Row(data, start)


def states(program, old, comparison):
    """First gate at the bank, then each command and the resulting pair."""
    a = 1 ^ old ^ (comparison or 0)
    b = int(comparison == 0)
    yield 0, 0, a, b
    for p in program:
        u, v = pair(p)
        yield u, v, a, a | b
        a, b = u ^ (v | a), v ^ (a | b)
        yield 0, 0, a, b


def episode(program, old, m, latch, comparison, visit, expected):
    """Record windows and assertions. Every coordinate is in the original row."""
    def expect(t, i, bits):
        expected[visit+t, visit+i, len(bits)] = bits

    row = bank(program, old, m, latch)
    changed = old ^ (comparison or 0)
    rails = "10" if comparison is None else str(comparison)*2
    expect(0, 10-len(row), row[:-2]+str(changed)+"1"+rails)
    for t, (u, v) in enumerate(low(program)):
        expect(t, 6-t, f"{u}{v}")
    for t, (u, v, a, b) in enumerate(states(program, old, comparison), 1):
        expect(t, 8-t, f"{u}{v}{a}{b}")
    if latch and a:
        raise ValueError("the latch port requires a final zero accumulator")
    pin = 24+12*m
    delta = 8-t+2+int(latch)-pin
    answer = b if latch else a
    expect(t, delta-1, "01"+header(m)+str(answer))
    positive = 1+3*m
    for j in range(positive+1):
        k = 4+2*j
        expect(t+k, delta+2*j+13, str(int(j == positive)))
        expect(t+k, delta+pin-k, str(answer))
        delay = (8 if answer else 4) if j == positive else 2
        for d in range(9):
            expected[visit+t+k+d, visit+delta+2*j+11, 2] = d >= delay
    return a, b, delay


def check(x, expected, backend):
    windows = sorted(expected)
    engine, raw = sample(x, windows, backend)
    for key, data in zip(windows, raw):
        want = expected[key]
        observed = (data == "01") if isinstance(want, bool) else data
        if observed != want:
            raise AssertionError((key, data, want))
    return engine


def direct(program, old, m, latch, comparison, backend="python"):
    """A pass starting at the loaded bank, without an address wait."""
    word = bank(program, old, m, latch)
    expected = {}
    state = episode(program, old, m, latch, comparison, 0, expected)
    x = Row(expected[0, 10-len(word), len(word)+2], 10-len(word))
    return check(x, expected, backend), state


def replay(a, b, program="001", old=1, m=0, latch=False, backend="auto", limit=13):
    word = bank(program, old, m, latch)
    d = short(word, limit)
    x = seed(word, d, a, b)
    period = 6 << d
    t = period*(min(2*a, 2*b+1)+1)
    c = int(a <= b)
    expected = {(i, i+10, 2): "10" for i in range(t-1)}
    expected[t-1, t+9, 2] = str(1-c)+"1"
    for i in range(0, t, period):
        episode(program, old, m, latch, None, i, expected)
    result = episode(program, old, m, latch, c, t, expected)
    return check(x, expected, backend), t-1, result


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("a", type=int, nargs="?", default=0)
    p.add_argument("b", type=int, nargs="?", default=0)
    p.add_argument("--program", default="001")
    p.add_argument("--old", type=int, default=1)
    p.add_argument("--count", type=int, default=0)
    p.add_argument("--latch", action="store_true")
    p.add_argument("--backend", default="auto")
    p.add_argument("--limit", type=int, default=13, help="largest tested stride exponent")
    args = p.parse_args()
    engine, t, (a, b, delay) = replay(args.a, args.b, args.program, args.old,
                                       args.count, args.latch, args.backend, args.limit)
    print(f"{engine}   first high at {t}   answer {a}{b}   release after {delay}")


if __name__ == "__main__":
    main()
