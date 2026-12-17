"""A Rule 30 address selector and conditional writes on two interleaved words."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.tally.compass_tally import Board, decode, depth, evolve, rank
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Words:
    x: int
    y: int

    def __post_init__(self):
        if min(self.x, self.y) < 0:
            raise ValueError("words must be nonnegative")

    def bit(self, j):
        return ((self.y if j % 2 else self.x) >> (j//2)) & 1

    def index(self):
        """Rank whose reflected Gray code interleaves x and y."""
        width = 2*max(self.x.bit_length(), self.y.bit_length())
        w = sum(self.bit(j) << j for j in range(width))
        n = 0
        while w:
            n ^= w
            w >>= 1
        return n

    def step(self):
        j = depth(self.index())
        mask = 1 << (j//2)
        return Words(self.x, self.y ^ mask) if j % 2 else Words(self.x ^ mask, self.y)


def state(n):
    if n < 0:
        raise ValueError("negative rank")
    w = n ^ (n >> 1)
    def read(k):
        return sum(((w >> i) & 1) << (i//2) for i in range(k, w.bit_length(), 2))
    return Words(read(0), read(1))


@dataclass(frozen=True)
class Gate:
    target: int
    selector: int
    delay: int
    bias: int


@lru_cache(maxsize=128)
def gate(q, j):
    """A finite reference independent of the current input words."""
    if j < 0:
        raise ValueError("negative address")
    r = q.ray(j+1)
    t = q.P*(rank((1 << j)-1) % (1 << (j+2)))+1
    word = evolve(int(q.header[::-1], 2) << q.distance(j+1), t)
    h = ((word >> 1) & -(word >> 1)).bit_length()
    if not 1 <= h <= q.ray(j)-r:
        raise AssertionError(("reference", j, h))
    return Gate(r, r+h, (h+1)//2, word & 1)


def read(word, length, precision):
    """Decode a launch without either initial word or the header contents."""
    remaining, count, data = decode(word, 0, length, precision)
    if remaining != Board(0, data).cap():
        raise ValueError("expected a full entry")
    return state(count), data


@dataclass(frozen=True)
class Record:
    tick: int
    inputs: Words
    selected: int
    writes: str
    output: Words


def replay(u, steps, data="", backend="auto"):
    """Check a single ordinary orbit, including every passing record."""
    if steps < 1:
        raise ValueError("need at least one step")
    q = Board(0, data)
    base = u.index()
    stop = base+steps
    bits = max(1, stop.bit_length())
    lo = q.ray(bits)
    top = q.distance()+len(q.header)
    initial = q.encode(q.cap(), base, backend)
    windows = []

    def tick(n):
        return q.P*(rank(n)-rank(base))

    for n in range(base, stop+1):
        t = tick(n)
        windows.append((t, t+lo, top-lo))
        if n != stop:
            for j in range(depth(n)+1):
                g = gate(q, j)
                windows.append((t+g.delay, t+g.delay+g.target, 1))
    windows.sort()
    used, raw = sample(initial, windows, backend)
    samples = dict(zip(windows, raw))
    previous = {}
    log = []
    for n in range(base, stop+1):
        t = tick(n)
        x = Row(samples[t, t+lo, top-lo], lo)
        value, stored = read(x, len(data), bits)
        if (value, stored) != (u, data):
            raise AssertionError(("decode", n, value, stored))
        if n == stop:
            break
        out = u.step()
        last = depth(n)
        written = ""
        for j in range(last+1):
            g = gate(q, j)
            flag = x[g.selector]
            old = x[g.target]
            result = int(samples[t+g.delay, t+g.delay+g.target, 1])
            mask = g.bias & flag
            if not (x[q.ray(j)] == flag == int(j == last)
                    and old ^ mask == u.bit(j)
                    and result == old ^ flag and result ^ mask == out.bit(j)
                    and t+g.delay < tick(n+1)):
                raise AssertionError(("write", n, j, old, result, flag))
            if j in previous:
                old_n, prior, enabled, was = previous[j]
                if (old_n+(1 << j) != n or prior ^ g.bias != old
                        or was != u.bit(j) or flag == enabled):
                    raise AssertionError(("handoff", n, j))
                if enabled and (old != was or last < j+1 or (last == j+1) != bool(old)):
                    raise AssertionError(("address", n, j))
            previous[j] = n, result, flag, out.bit(j)
            written += str(result)
        log.append(Record(t, u, last, written, out))
        u = out
    return used, log


@dataclass(frozen=True)
class Comparison:
    edit: tuple
    launch: int
    record: int
    written: int
    returned: int
    ordinary_stop: bool
    edited_stop: bool


def compare(u, data="", backend="auto"):
    """Flip one selected result after the write, before the next visit."""
    q = Board(0, data)
    n = u.index()
    j = depth(n)
    g = gate(q, j)
    time = q.P*(rank(n+(1 << j))-rank(n))
    edit = g.delay, g.delay+g.target
    initial = q.encode(q.cap(), n, backend)
    r = g.target
    src = q.distance()-2
    d = src-r
    windows = [(edit[0], edit[1], 1), (time, time+r-1, src+3-r),
               (time+1, time+r, 1)]
    windows.extend((time+s, time+src-s-1, 2) for s in range(d//2+1))
    windows.sort()
    outcomes = []
    for changed in (None, edit):
        used, raw = sample(initial, windows, backend, flip=changed)
        samples = dict(zip(windows, raw))
        written = int(samples[edit[0], edit[1], 1])
        launch = Row(samples[time, time+r-1, src+3-r], r-1)
        if cone(launch, r+1, src+2) != "0"*(d-1)+"11":
            raise AssertionError(("not reached", d, launch))
        answer = launch[r]
        expected = written ^ g.bias ^ int(changed is not None)
        if answer != expected or int(samples[time+1, time+r, 1]) != answer ^ launch[r-1]:
            raise AssertionError(("consumption", answer, expected))
        for s in range(d//2):
            if samples[time+s, time+src-s-1, 2] != "01":
                raise AssertionError(("early stop", s))
        pair = samples[time+d//2, time+src-d//2-1, 2]
        stops = pair[0] == "1" if d % 2 else pair[1] == "0"
        if stops != bool(answer):
            raise AssertionError(("stop", d, pair, answer))
        outcomes.append(stops)
    value = u.step().bit(j)
    if outcomes != [bool(value), not value]:
        raise AssertionError(("selected record", j, value, outcomes))
    return used, Comparison(edit, time, j, written, value, *outcomes)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--data", default="")
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "avx512", "avx2", "scalar", "python"))
    args = parser.parse_args()
    initial = Words(args.x, args.y)
    if args.compare:
        print(*compare(initial, args.data, args.backend))
    else:
        name, records = replay(initial, args.steps, args.data, args.backend)
        print(name, "rank", initial.index(), "stored", repr(args.data))
        print("    tick    X    Y   target      raw   next X   next Y")
        for row in records:
            target = "XY"[row.selected % 2]+str(row.selected//2)
            print(f"{row.tick:8d} {row.inputs.x:4d} {row.inputs.y:4d} {target:>8} "
                  f"{row.writes:>8} {row.output.x:8d} {row.output.y:8d}")
