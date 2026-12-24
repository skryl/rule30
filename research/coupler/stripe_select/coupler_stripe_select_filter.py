"""Compile a two-bit latch program into a live comparison with a growing register."""

from functools import lru_cache
from itertools import product

from research.coupler.stripe_bank.coupler_stripe_bank_query import observe
from research.coupler.stripe_select.coupler_stripe_select_bank import (
    PHASES, TAPS, Row, bank, cross, inverse, sample, word,
)
from research.coupler.stripe_select.coupler_stripe_select_latch import (
    PATTERNS, act, advance, prior,
)


@lru_cache(maxsize=128)
def sender(program, n):
    """Build the converter and earlier instructions without either input."""
    if not 0 <= n < len(TAPS) or any(op not in PATTERNS for op in program):
        raise ValueError("expected known latch operations and at most two lower bits")
    d = (PHASES[n] - 66*len(program) - 67) % 4
    t = 66*len(program) + 67 + d
    j = 129+2*d
    pattern = 19707 if d % 2 else 5927
    z = inverse(pattern << 1, 17, 56+d)
    for op in reversed(program):
        v = PATTERNS[op]
        base = advance(v | (38 << 16), 8) % 1024
        z = prior(z, j, base, 10, 2) % (1 << j)
        z = inverse(prior(z, j, v, 16, 8), j+16, 56)
        j += 128
    # One fixed representative of the four live states.
    x = z | (2 << j)
    before = []
    for _ in range(t):
        before.append(((x >> 1) & 1, (x >> 2) & 1))
        x ^= (x >> 1) | (x >> 2)
    return word(z, j)[1:], tuple(before)


def lower(bits, date):
    """Get the western clock through J-3, in descending ray order."""
    j = TAPS[len(bits)]
    if len(bits) < 2:
        for t, row in enumerate(bank.reference(j, 1100)):
            if t >= 960 and (t-date) % 4 == 0 and all(
                    (row >> (i-1)) & 1 == b for i, b in zip(TAPS, bits)):
                return f"{row & ((1 << (j-3))-1):0{j-3}b}"
    else:
        cols = cross.board()
        for t in range(date, date+16, 4):
            d = (t-cross.BASE) % 16
            if all((cols[i] >> d) & 1 == b for i, b in zip(TAPS, bits)):
                return "".join(str((col >> d) & 1) for col in reversed(cols[1:j-2]))
    raise AssertionError("no matching lower word")


@lru_cache(maxsize=256)
def fixed(program, bits):
    if any(b not in (0, 1) for b in bits):
        raise ValueError("lower bits must be binary")
    tape, pairs = sender(program, len(bits))
    t = len(pairs)
    j = TAPS[len(bits)]
    delta = 2*t-(j-3)
    length = 28*t-delta
    top = lower(bits, t)
    background = bank.periodic(t % 4)
    tail = "".join(str(background >> (-i % 28) & 1)
                   for i in range(length + 56 - len(top)))
    west = bank.bridge.inverse(pairs, top + tail)
    if west[length:] != bank.WEST*2:
        raise AssertionError("unrestored western phase")
    return west[:length][::-1]+tape, t, delta


def prepare(program, bits, a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("two binary inputs required")
    data, t, delta = fixed(tuple(program), tuple(bits))
    return Row(data+f"{a}1{b}{b}", 1-28*t, left=bank.WEST), t, delta


def replay(program, bits, a, b, backend="auto"):
    """Apply ordinary Rule 30 throughout. Check expected states after sampling."""
    row, t, delta = prepare(program, bits, a, b)
    windows = []
    for i in range(len(program)):
        time = 66*i+56
        r = 129+2*((t-67) % 66)+128*(len(program)-i-1)
        windows.append((time, r-delta+time+16, 7))
    values = sample(row, windows, backend)[1] if windows else ()
    state = a, b
    for op, v in zip(program, values):
        if (int(v[0]), int(v[1]), int(v[6])) != (state[0], 1, state[1]):
            raise AssertionError((op, v, state))
        state = act(op, *state)
    name, pulse, trace = observe(row, t, bits, (state[0], 0, state[1]), backend)
    return name, pulse, state, trace


def table(n, backend="auto"):
    data = {}
    for vector in product((0, 1), repeat=n+2):
        w, a, b = vector[:-2], vector[-2], vector[-1]
        name, p, _, values = replay(("set",), w, a, b, backend)
        answer = values[16 << n]
        if answer != (a if p else (1-a) & b):
            raise AssertionError((vector, p, answer))
        data[vector] = p, answer
    if n and sum(v for _, v in data.values()) % 2 != 1:
        raise AssertionError("even truth table")
    return name, data


if __name__ == "__main__":
    for n in range(3):
        name, rows = table(n)
        for w in product((0, 1), repeat=n):
            print(name, w, "signal", rows[w+(0, 0)][0], "results",
                  "".join(str(rows[w+pair][1]) for pair in product((0, 1), repeat=2)))
