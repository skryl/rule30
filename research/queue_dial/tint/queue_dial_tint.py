"""Stationary endpoint of an external, distributed Rule 30 reader.

Each stage consumes its current bit and an incoming flag. Bit masks
run finite stretches of the relay in parallel. No orbit cell is
edited, and the queue state is used only in the independent checks.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program
from research.queue_dial.bearing.queue_dial_bearing import initial


@dataclass(frozen=True)
class Visit:
    age: int
    token: tuple[int, bool]

    @property
    def tick(self):
        return 1+2*self.age


def rotate(a, b, enabled):
    """The two masks encode residues one and two. All other bits encode zero."""
    return (a & ~enabled) | (enabled & ~(a | b)), (b & ~enabled) | (a & enabled)


def stream(row, horizon, stride):
    """Produce every stationary token through the requested logical age."""
    size = len(row.data)
    first = 1 << (size-1)
    west = 2*(horizon+1)
    x = int(cone(row, -west, size)[::-1], 2)
    refs = sum(bit(77+38*(m//2)-m%2) << (west-1-m) for m in range(west))
    mask = (1 << west)-1
    right = (mask//3)*2
    previous = upper = cap = enabled = past = 0
    count1 = count2 = out1 = out2 = active = fresh = 0
    history, tokens = {}, []
    for t in range(1, 2*horizon+2):
        x = step(x)
        if t % stride == 0 or t == 2*horizon+1:
            history[t] = x

        # Eastern comparisons proceed down a vertical column.
        i = first-t
        if 0 <= i < size:
            cap |= (x >> west) & (1 << i)
        incoming = ((previous >> 1) | ((upper & 1) << (west-1))) & right
        upper = ((upper >> 1) | (1 << (size-1))) & ~((x >> west) ^ cap)

        # One westward stage per tick, right bit followed by left bit.
        differs = (x ^ refs) & mask
        passed = incoming & ~differs
        checking = incoming | (passed >> 1)
        previous = checking & ~differs
        z = t-1-first
        if 0 <= z <= horizon:
            enabled |= (3 << (west-2-2*z)) & ~previous
        pulse = checking & differs & enabled

        # Count previously activated sides modulo three. A fresh signal
        # updates the latch after its incoming color has been captured.
        a, b = count1 >> 2, count2 >> 2
        mid1, mid2 = rotate(a, b, past & right)
        count1, count2 = rotate(mid1, mid2, (past << 1) & right)
        r, l = pulse & right, (pulse << 1) & right
        out1 = (out1 >> 2) | (r & a) | (l & mid1)
        out2 = (out2 >> 2) | (r & b) | (l & mid2)
        active = (active >> 2) | r | l
        fresh = (fresh >> 2) | (r & ~past) | (l & ~(past << 1))
        past |= pulse

        if t % 2:
            at_zero = 1 << (west-t)
            value = None
            if active & at_zero:
                color = int(bool(out1 & at_zero)) + 2*int(bool(out2 & at_zero))
                value = (color, bool(fresh & at_zero))
            tokens.append(value)
    return tokens, history


def reference(age, first):
    if age == 0 or age % first:
        return None
    q = age//first
    p = q & -q
    return ((p.bit_length()-1) % 3, q == p)


def appointments(program, w, feed):
    """Use only packet arrivals, initialized widths and the finite program."""
    h = r = 1 << (len(initial(program, w).data)-2)
    s = 2*h

    def append(word):
        nonlocal r, s
        for b in word:
            s += r*(4+2*int(b))
            r *= 8

    append(w)
    out = []
    while s < len(feed):
        token = feed[s]
        out.append(Visit(s, token))
        if token == (0, True):
            break
        if token not in ((0, False), (2, True), (2, False)):
            raise AssertionError("invalid command packet")
        high = token[0] == 2
        s += (8 if high else 10)*h
        h *= 8
        if high:
            append(program.rules[(len(out)-1) % len(program.rules)])
    return out


def replay(program, w, horizon, backend="auto", stride=1):
    """Cross-check the physical simulation, exact stream and selected appointments."""
    if horizon < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and positive stride")
    row = initial(program, w)
    feed, history = stream(row, horizon, stride)
    west = 2*(horizon+1)
    windows = [(t, t-west, west+len(row.data)) for t in history]
    mode, raw = sample(row, windows, backend)
    if [int(v[::-1], 2) for v in raw] != list(history.values()):
        raise AssertionError("native cone disagrees")
    first = 1 << (len(row.data)-1)
    if feed != [reference(s, first) for s in range(horizon+1)]:
        raise AssertionError("stationary packet stream disagrees")
    visits = appointments(program, w, feed)
    expected = []
    h = first//2
    for _, v in program.states(w, len(visits)):
        age = h*(body(v)+2)
        if age > horizon:
            break
        token = ((0, True) if not v else (0, False) if v[0] == "0" else (2, len(v) == 1))
        expected.append(Visit(age, token))
        h *= 8
    if visits != expected:
        raise AssertionError("selected appointments disagree")
    return mode, feed, visits, len(history)


if __name__ == "__main__":
    for rules, w, horizon in [(("1",), "0", 256), (("1",), "1", 256),
                              (("0",), "1", 2048)]:
        mode, feed, steps, count = replay(Program(rules), w, horizon)
        print(mode, rules, w, steps, count, "physical rows")
