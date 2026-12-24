"""Ten western commands followed by indefinite raw WestEight feedback."""

import argparse
from functools import cache
import random

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

from . import bobbin_relay_rail_twin_gated_west_eight as west


STATES = (170, 171, 172, 184, 213)


def token(op):
    if not 0 <= op < 10:
        raise ValueError("command must be a decimal digit")
    return 2*STATES[op//2]+op%2


def block(word):
    for _ in range(8):
        word ^= (word >> 1) | (word >> 2)
    return word


def transfer(op, word):
    return block(token(op) | (word << 9))


@cache
def inverse():
    return bytes(block(v << 1) & 1 for v in range(65536))


def baseline(width):
    return (west.EDGE+west.PERIOD*((width+64)//65))[:width]


def profile(program):
    """Sweep out from the nine contact bits. Reconstruct the entire west
    from left permutivity, with no chart of headers and no eastern data.
    """
    target = west.EDGE
    tape = inverse()
    for op in reversed(program):
        t = token(op)
        state = t
        prefix = list(format(t, "09b"))
        tail = baseline(len(target)+554)
        for ch in target+tail[len(target):-9]:
            b = tape[state] ^ int(ch)
            prefix.append(str(b))
            state = ((state << 1) | b) & 65535
        result = "".join(prefix)
        if result[-16:] != tail[-16:]:
            raise ArithmeticError("tail did not synchronize")
        end = len(result)
        while end > 9 and result[end-1] == tail[end-1]:
            end -= 1
        target = result[:end]
    return target


def launch(program, word):
    if word < 0:
        raise ValueError("expected a finite unsigned word")
    p = profile(program)
    phase = (len(p)-len(west.EDGE)) % 65
    period = west.PERIOD[phase:] + west.PERIOD[:phase]
    return Row(p[::-1]+bin(word)[2:][::-1], -len(p), period)


def unstep(output):
    """An external diagnostic reconstruction of the preceding word."""
    v = 0
    for bit in bin(output)[2:]:
        v = (v << 1) | (int(bit) ^ int(bool(v & 3)))
    return v


def decode(v, count):
    """Undo a known number of command steps externally."""
    if count < 0:
        raise ValueError("negative instruction count")
    ops = []
    for _ in range(count):
        for _ in range(8):
            v = unstep(v)
        t = v & 511
        ops.append(2*STATES.index(t >> 1) + (t & 1))
        v >>= 9
    return tuple(reversed(ops)), v


def headers():
    """Check all 60 transitions without using the Lean transition table."""
    for op in range(10):
        for nxt in (0, 2, 4, 6, 8, None):
            p = (op,) if nxt is None else (op, nxt)
            loaded = profile(p)
            w = int((loaded+baseline(100)[len(loaded):])[:17], 2)
            target = 52 if nxt is None else token(nxt) >> 1
            for v in range(128):
                if block(w | (v << 17)) & 255 != target:
                    raise ArithmeticError(("header", op, nxt, v))
            yield w


def replay(program, word, ordinary=12, backend="auto"):
    """All command inputs, all eastern register bits and the permanent phase."""
    if ordinary < 0:
        raise ValueError("negative tail length")
    n = len(program)
    x = launch(program, word)
    windows = [(8*j, -j-70, 70+16+9*j+word.bit_length())
               for j in range(n+ordinary+1)]
    engine, out = sample(x, windows, backend)
    v = word
    trace = []
    for j, bits in enumerate(out):
        raw = int(bits[70:][::-1], 2)
        if raw != v:
            raise ArithmeticError(("word", j))
        trace.append(v)
        if j < n:
            if int(bits[61:70][::-1], 2) != token(program[j]):
                raise ArithmeticError(("command", j))
            v = transfer(program[j], v)
        else:
            if bits[:70] != west.PROFILE[::-1]:
                raise ArithmeticError(("permanent", j))
            v = west.advance(v)
    return engine, trace


def check(deep=False, backend="auto"):
    print("verified headers", len(set(headers())))
    print("gate weights", [sum(transfer(m, w) & 1 for w in range(256)) for m in range(10)])
    rng = random.Random(20261224)
    program = tuple(rng.randrange(10) for _ in range(256 if deep else 24))
    w = (1 << 30) + 7
    ordinary = 256 if deep else 24
    engine, trace = replay(program, w, ordinary, backend)
    if decode(trace[len(program)], len(program)) != (program, w):
        raise ArithmeticError("register decode")
    print(engine, "commands", len(program), "ordinary", ordinary,
          "west", len(profile(program)), "final length", trace[-1].bit_length())
    for i in (0, len(program)//2, len(program)-1):
        change = program[:i]+(program[i] ^ 1,) + program[i+1:]
        _, alt = replay(change, w, ordinary, backend)
        for j, (a, b) in enumerate(zip(trace, alt)):
            expected = 0 if j <= i else 1+9*(j-i-1)
            if (a ^ b).bit_length() != expected:
                raise ArithmeticError(("rightmost", i, j))
        print("toggle", i+1, "last differing lane", (trace[-1] ^ alt[-1]).bit_length()-1)
    distance = 2048 if deep else 256
    n = 2*distance if deep else distance
    lead = (4, 1, 7, 8, 2, 5)
    _, a = replay(lead, 0, n, backend)
    _, b = replay(lead, 1 << distance, n, backend)
    j, k = west.compare(distance, a, b)
    print("changed site", distance, "first response turn", j, "isolated turn", k)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--deep", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    check(args.deep, args.backend)


if __name__ == "__main__":
    main()
