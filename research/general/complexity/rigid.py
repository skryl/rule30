"""Classify rows shifting west by one site in eight ticks, then test their ports."""

import argparse
from functools import cache

from research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_command import (
    block, inverse, token,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_west_eight_logic import image
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def rotate(word, i):
    i %= len(word)
    return word[i:] + word[:i]


@cache
def survivors():
    """Strip away states without a predecessor until only cycles remain."""
    inv = inverse()
    # State s holds sites i+1 through i+16, little-endian. We need the
    # output at i+8 to agree with the input at i+9. This fixes site i.
    step = [((s << 1) & 65535) | (inv[s] ^ ((s >> 8) & 1)) for s in range(65536)]
    live = set(range(65536))
    depths = [len(live)]
    while True:
        smaller = {step[s] for s in live}
        if smaller == live:
            break
        live = smaller
        depths.append(len(live))
    return tuple(depths), {s: step[s] for s in live}


def waves():
    """Write each cycle once, in *increasing* site order."""
    _, step = survivors()
    remaining = set(step)
    while remaining:
        s = min(remaining)
        bits = []
        while s in remaining:
            bits.append(str(s & 1))
            remaining.remove(s)
            s = step[s]
        yield ''.join(reversed(bits))


def commands():
    """Identify the nine sites immediately before site zero."""
    codes = {token(op): op for op in range(10)}
    for w in waves():
        for i in range(len(w)):
            b = rotate(w, i)
            op = codes.get(int((9*b)[-9:][::-1], 2))
            if op is not None:
                yield op, b


def barrier(w, end):
    """Two adjacent strips and any seven eastern bits restore the last strip."""
    if len(w) != 67:
        raise ValueError("expected a 67-site strip")
    a = int(rotate(w, end)[::-1], 2)
    return all((block(a | (a << 67) | (v << 134)) >> 58) % (1 << 67) == a
               for v in range(128))


def bright():
    """Smallest closed byte set containing every byte congruent to 1 mod 4."""
    states = set(range(1, 256, 4))
    while True:
        nxt = states | image(states, 5)
        if nxt == states:
            return states
        states = nxt


def protect(op, w):
    window = 17 if op == 2 else 16 if op in (7, 8, 9) else 15
    if op == 5:
        # The contact stays high even when the surrounding byte can change.
        port = 2
        ok = w[:2] == '10' and barrier(w, 0) and all(v & 1 for v in bright())
    else:
        port = 14 if op in (7, 8) else 2 if op in (2, 9) else 1
        ok = barrier(w, port)
    if not (ok and barrier(w, window)):
        raise ArithmeticError(("failed cut", op))
    return port, window


def replay(backend='auto'):
    """Each call to sample runs one launch with no changes during evolution."""
    for w in waves():
        engine, actual = sample(Row('', 0, w[::-1], w), [(8, -1, len(w))], backend)
        if actual != [w]:
            raise ArithmeticError(("drift", w, actual))
    by_op = dict(commands())
    for op, w in by_op.items():
        port, window = protect(op, w)
        for cut, width in [(port, 1), (window, 8)]:
            row = Row(w[:cut], 0, w[::-1], '1101000')
            probes = [(8*t, -t, width) for t in (0, 1, 2, 5, 6, 31, 128, 1024)]
            _, actual = sample(row, probes, backend)
            if any(bits != w[:width] for bits in actual):
                raise ArithmeticError(("tail", op, cut, actual))
    for op, flip, t, x in [(2, 16, 40, 2), (8, 13, 48, -6)]:
        w = by_op[op]
        changed = w[:flip] + str(1-int(w[flip])) + w[flip+1:]
        for word, expected in [(w, "0"), (changed, "1")]:
            row = Row(word, 0, w[::-1], w)
            _, actual = sample(row, [(t, x, 1)], backend)
            if actual != [expected]:
                raise ArithmeticError(("witness", op, word, actual))
    return engine


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("auto", "avx2", "avx512"), default="auto")
    args = parser.parse_args()
    depths, _ = survivors()
    print("predecessor steps", len(depths)-1, "survivors", depths[-1])
    print("periods", *sorted(map(len, waves())))
    for op, w in sorted(commands()):
        port, window = protect(op, w)
        print("command", op, "contact", port, "window", window)
    print("replay passed", replay(args.backend))


if __name__ == '__main__':
    main()
