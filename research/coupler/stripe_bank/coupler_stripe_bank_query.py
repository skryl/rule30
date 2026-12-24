"""A live comparison selects whether a bit survives at a moving register."""

from functools import lru_cache
from itertools import product

from research.coupler.stripe_bank.coupler_stripe_bank_degree import (
    TAPS, Row, bank, prefixes, sample,
)


@lru_cache(maxsize=7)
def western(bits):
    """Phase zero on the first few taps. No request or payload is used."""
    n = len(bits)
    if n >= len(TAPS) or any(b not in (0, 1) for b in bits):
        raise ValueError("expected zero to two lower bits")
    last = TAPS[n]-3
    if n == 2:
        return prefixes()[bits][:last]
    for t, w in enumerate(bank.reference(last, 1200)):
        if t >= 960 and t % 4 == 0 and all(
                (w >> (j-1)) & 1 == b for j, b in zip(TAPS, bits)):
            return f"{w:0{last}b}"[::-1]
    raise AssertionError("missing lower word")


def layout(bits, ask, high, data):
    if any(b not in (0, 1) for b in (ask, high, data)):
        raise ValueError("expected three literal bits")
    return Row(western(tuple(bits)) + f"{ask}{high}{data}", 1, left=bank.WEST)


def observe(row, start, bits, inputs, backend):
    """Read physical windows from launch up to six turns and a further tick."""
    n = len(bits)
    j, span = TAPS[n], 4 << n
    a, h, b = inputs
    windows = []
    for t in range(6*span+2):
        if not t % span:
            windows.extend((start+t, i-(start+t), 1) for i in TAPS[:n])
        windows.append((start+t, j-3-(start+t), 6))
    engine, words = sample(row, windows, backend)
    frames, it = [], iter(words)
    for t in range(6*span+2):
        if not t % span and tuple(int(next(it)) for _ in range(n)) != tuple(bits):
            raise AssertionError(("lower bits", bits, inputs, t))
        frames.append(tuple(map(int, next(it))))
    p = frames[0][0]
    if frames[0][1:4] != (a, h, b):
        raise AssertionError(("port", inputs))
    if not h and frames[1][2] != (p ^ a):
        raise AssertionError("wrong mismatch flag")
    answer = (a == p) & (h | b)
    for turn in range(1, 7):
        t = span*turn
        if frames[t][3] != (answer ^ (turn % 2)):
            raise AssertionError(("read", bits, inputs, t))
        if turn in (4, 6):
            if frames[t][1:5] != (p, 0, answer, 1):
                raise AssertionError(("recovery", bits, inputs, t))
            if frames[t+1][3:6] != ((1-a) if h or b else p, 1, 1-answer):
                raise AssertionError(("choice", bits, inputs, t))
    return engine, p, tuple(f[3] for f in frames)


def check(bits, backend="auto"):
    outputs = {}
    for inputs in product((0, 1), repeat=3):
        row = layout(bits, *inputs)
        engine, p, outputs[inputs] = observe(row, 0, bits, inputs, backend)
    for a in (0, 1):
        x, y = (outputs[a, 0, b][2:] for b in (0, 1))
        if any((u ^ v) != (p == a) for u, v in zip(x, y)):
            raise AssertionError(("retention", bits, a))
    return engine, p, outputs


if __name__ == "__main__":
    for width in range(3):
        for w in product((0, 1), repeat=width):
            name, pulse, traces = check(w)
            print(name, w, "signal", pulse, "turn 4",
                  "".join(str(v[16 << width]) for v in traces.values()))
