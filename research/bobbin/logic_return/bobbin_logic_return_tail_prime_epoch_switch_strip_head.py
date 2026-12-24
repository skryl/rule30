"""Seven local kernels on a finite data word, checked against ordinary Rule 30."""

from collections import Counter

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip as strip
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def instruction(v):
    """Duration in ordinary ticks and shift in settled pairs."""
    c, d, e, f, g, h, i, j = map(int, (v[:8] + "00000000")[:8])
    if c or d:
        return 2, 0
    if e:
        return 3, 1
    if not f:
        return 2, 1
    if g and (h or i):
        return 3, 2
    if not (g or h):
        if i:
            return 3, 3
        if j:
            return 4, 4
    return 4, 3


def rewrite(v):
    """Apply the selected radius-d local rule. No control-state search."""
    d, pairs = instruction(v)
    width = len(v) + d - 2 * pairs
    n = int(v[::-1] or "0", 2) << d
    for _ in range(d):
        n = (n << 1) ^ (n | (n >> 1))
    n >>= d + 2 * pairs
    if n.bit_length() > width:
        raise AssertionError("overflow")
    return format(n, f"0{width}b")[::-1] if width else ""


def restore(v):
    """No record of the forward branch or prior tape width is required."""
    w = "00" + v
    for d in range(1, 5):
        w = strip.back(w)
        if (w + "00").startswith("00"):
            if d == 1 or len(w) < 2:
                raise ValueError("not a possible successor")
            return w[2:]
    raise ValueError("not a possible successor")


def check(v):
    """Compare one instruction to the independent, trimmed one-tick model."""
    binary(v)
    d, pairs = instruction(v)
    w = "00" + v
    advance = 0
    for t in range(1, d + 1):
        s, w = strip.tick(w)
        advance += s
        if (w + "00").startswith("00") != (t == d):
            raise AssertionError("incorrect first return")
    new = rewrite(v)
    if advance != pairs or w != "00" + new or restore(new) != v:
        raise AssertionError((v, d, pairs, w, new))


def replay(m, b, payload, instructions, backend="auto"):
    """Verify instruction boundaries and intervening ticks on the full orbit."""
    if instructions < 0:
        raise ValueError("negative instruction count")
    word = strip.launch(m, b, payload)
    row = Row(word, 1, left="10")
    for _ in range(4):
        _, word = strip.tick(word)
    if not word.startswith("00"):
        raise AssertionError("no ready state")
    start = v = word[2:]
    pairs, t = 5, 4
    operations = Counter()
    checkpoints = {t: (pairs, v)}
    for _ in range(instructions):
        d, shift = instruction(v)
        operations[d - 2 * shift] += 1
        v = rewrite(v)
        pairs += shift
        t += d
        checkpoints[t] = pairs, v
    windows = [(s, -2, len(row.data) + s + 5) for s in range(4, t + 1)]
    engine, observed = sample(row, windows, backend)
    for s, x in enumerate(observed, 4):
        if x[:3] != "101" or x[-2:] != "00":
            raise AssertionError("exterior mismatch")
        cleared, active = strip.trim(x[3:-2])
        if s in checkpoints:
            p, data = checkpoints[s]
            if (cleared, active) != (p, "00" + data):
                raise AssertionError((s, cleared, active, p, data))
        elif (active + "00").startswith("00"):
            raise AssertionError(f"missed return at tick {s}")
    past = v
    for _ in range(instructions):
        past = restore(past)
    if past != start:
        raise AssertionError("failed to invert the instruction chain")
    return engine, t, pairs, len(v), operations


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("steps", nargs="?", type=int, default=512)
    parser.add_argument("--blocks", type=int, default=1)
    parser.add_argument("--bit", type=int, default=0)
    parser.add_argument("--payload", default="10100")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = replay(args.blocks, args.bit, args.payload, args.steps, args.backend)
    name, time, pairs, length, counts = result
    print(f"{name}  steps={args.steps}  tick={time}  pairs={pairs}  length={length}")
    print(" ".join(f"{i:+}={counts[i]}" for i in range(-4, 3)))
