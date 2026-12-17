"""Finite Dusk installation and suffix checks. Deep contacts use the Lean proofs."""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import step
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row


def transform(w):
    m = int(w[1:2] or 0)
    return "".join(str(int(c) ^ (m and j % 10 in (1, 3, 6, 8))) for j, c in enumerate(w))


def veil(m, n, w):
    return "".join(str(int(c) ^ (m and (n+j) % 3 != 2)) for j, c in enumerate(w))


def seed(w):
    """Installation relative to the common displacement."""
    x = Row(transform(w)+"01", 0, "111111000000")
    if w[1:2] != "1":
        return x
    a = int(cone(x, -78, len(x.data))[::-1], 2)
    for _ in range(34):
        a = step(a)
    return Row(f"{a:0{78+len(x.data)}b}"[::-1], -78, x.left)


@dataclass(frozen=True)
class Trial:
    copies: int
    head: int
    initial: str
    generated: str
    masked: str
    phase: int


def trial(r, m):
    if r < 1 or m not in (0, 1):
        raise ValueError("need a positive count and one mask bit")
    w = ("0100000010" if m else "0001001000") * (3*r)
    # The two input blocks never call rule four. Its contents are immaterial.
    p = Program(("10000", "10", "10000", "0", ""))
    slot, tape = list(p.states(w, len(w)))[-1]
    expected = ("100" if m else "010") * (3*r)
    masked = veil(m, len(w), tape)
    if (slot, tape, masked) != (0, expected, "010"*(3*r)):
        raise AssertionError("wrong generated triple")
    h = 1 << (len(w)+70+3*len(w))
    return Trial(3*r, int(tape[0]), w, tape, masked, h*(body(masked)+2))


def replay(r, backend="auto", ranks=11):
    if not 1 <= ranks <= 14:
        raise ValueError("finite replay supports one through fourteen tap ranks")
    u, v = (trial(r, m) for m in (0, 1))
    if u.phase != v.phase or transform(u.initial) != transform(v.initial):
        raise AssertionError("unequal phases or labels")
    x, y = seed(u.initial), seed(v.initial)
    # Include a complete 68-tick period and a set of finite dyadic suffixes.
    left = -320
    size = len(x.data)-left
    times = sorted(set(range(69)) | {1 << j for j in range(ranks)})
    mode, xs = sample(x, [(t, t+left, size) for t in times], backend)
    _, ys = sample(y, [(t, t+left, size) for t in times], mode)
    _, after = sample(x, [(t+34, t+34+left, size) for t in times], mode)
    if ys != after:
        raise AssertionError("the 34-tick relation failed")
    if xs[0][:36] != xs[68][:36] or any(a == b for a, b in zip(xs[0][:36], xs[34][:36])):
        raise AssertionError("wrong period or polarity")
    if len({bits[:12] for bits in xs[:68]}) != 68:
        raise AssertionError("unexpected shorter period")
    taps = []
    for j in range(ranks):
        i = times.index(1 << j)
        changed = [int(bits[0][::-1], 2) ^ int(bits[i][::-1], 2) for bits in (xs, ys)]
        a, b = (value.bit_length()-1 for value in changed)
        if a < 0 or a != b:
            raise AssertionError("wrong aligned tap")
        taps.append(left+a)
    return mode, u, v, tuple(taps)


if __name__ == "__main__":
    for r in (1, 2, 4, 8):
        mode, low, high, taps = replay(r)
        print(mode, len(low.initial), len(low.generated), low.phase.bit_length(), taps)
