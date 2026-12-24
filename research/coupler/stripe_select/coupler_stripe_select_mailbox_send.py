"""Send the answer of a delayed seven-cell gate to an arbitrary-width bank."""

from functools import lru_cache
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank import (
    TAPS, Row, bank, sample,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_response import (
    changes, check,
)
from research.coupler.stripe_select.coupler_stripe_select_filter import lower


PORTS = (93, 105, 130, 134, 150, 162, 177, 188, 226, 294, 303, 335, 370)
PINS = tuple(product((0, 1), repeat=2))


@lru_cache(maxsize=32)
def fixed(m, bits, c):
    """Prepare one prefix for all four input assignments. Never evaluate the gate."""
    if m < 0 or len(bits) >= len(TAPS) or any(b not in (0, 1) for b in (*bits, c)):
        raise ValueError("expected nonnegative delay, at most two lower bits, binary inputs")
    t, j = 105+56*m, TAPS[len(bits)]
    east = str(c) + "0"*(2*t-30) + "11010"
    z = int(east[::-1], 2)
    pairs = []
    for _ in range(t):
        pairs.append((z & 1, z >> 1 & 1))
        z ^= (z >> 1) | (z >> 2)
    # At T the clock's persistent zero at J-1 requires J-2 to equal J-3.
    previous = lower(bits, t)
    top = "0" + previous[0] + previous
    length = 26*t+j-1
    bg = bank.periodic(t % 4)
    base = "".join(str(bg >> (-i % 28) & 1) for i in range(length+56-len(top)))
    west = bank.bridge.inverse(tuple(pairs), top+base)
    if west[length:] != bank.WEST*2:
        raise AssertionError("west phase failed to return")
    return t, j, west[:length][::-1]+east


def seed(m, bits, c, a, b):
    if (a, b) not in PINS:
        raise ValueError("expected two gate bits")
    t, j, prefix = fixed(m, tuple(bits), c)
    return Row(prefix+str(a)+str(b), 1-28*t, left=bank.WEST), t, j


def replay(m, bits, c, a, b, backend="auto"):
    x, t, j = seed(m, bits, c, a, b)
    q = (1-a) & b
    probes = [(0, j-2*t, str(c)), (0, j-29, f"11010{a}{b}")]
    for u in range(33, t, 8):
        probes.append((u, j-u, str(q)))
    for u in range(3384, t, 4):
        value = q ^ ((u-3384)//4 % 2)
        for port in PORTS:
            k = j-29+port
            probes.extend(((u, k-u-2, f"{1-value}01"), (u+1, k-u-1, str(value))))
    probes.append((t, j-t, f"{c ^ q}1{q}"))
    p = 4 << len(bits)
    for i in range(7):
        u = t+i*p
        probes.append((u, j-u, str(c ^ q ^ (i % 2))))
        probes.extend((u, k-u, str(bit)) for k, bit in zip(TAPS, bits))
    probes.sort()
    engine, samples = sample(x, [(u, k, len(v)) for u, k, v in probes], backend)
    for (time, site, expect), got in zip(probes, samples, strict=True):
        if expect != got:
            raise AssertionError(((m, bits, c, a, b), time, site, expect, got))
    return engine, t, j, len(probes)


def reuse(m, c, backend="auto"):
    """All four orbits, one common time, then three returns for each old value."""
    j, p = TAPS[1], 8
    answers, flags = {}, set()
    for a, b in PINS:
        x, t, _ = seed(m, (), c, a, b)
        start = 4*t+1200
        low = x.start-len(x.left)
        windows = [(u, low-u, j+6-low) for u in range(start, start+9*p+5)]
        engine, frames = sample(x, windows, backend)
        answers[a, b] = changes(frames, p)
        if (a, b) == (0, 0):
            reference = frames
        elif a and frames != reference:
            raise AssertionError(("unequal histories for identical gate result", a, b))
        if (a, b) == (0, 1):
            offset = next(i for i in range(p) if answers[0, 0][i] != answers[0, 1][i])
            sign = answers[0, 0][offset]
            flags.add(check(reference, offset, p)[1])
        if (a, b) != (0, 0):
            flags.add(check(frames, offset, p)[1])
    if flags != {p, 2*p}:
        raise AssertionError("missing hold or toggle")
    table = tuple(answers[k][offset] for k in PINS)
    if table != (sign, 1-sign, sign, sign):
        raise AssertionError("the four orbits do not implement the gate")
    return engine, start+offset, table


if __name__ == "__main__":
    for m in (0, 59):
        for c in (0, 1):
            total = 0
            for n in range(3):
                for bits in product((0, 1), repeat=n):
                    for a, b in PINS:
                        name, t, _, count = replay(m, bits, c, a, b)
                        total += count
            print(name, "time", t, "C", c, "probes", total,
                  "next rank for empty lower word", reuse(m, c), flush=True)
