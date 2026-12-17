"""A physical two-bit test and variable returns on two Rule 30 registers."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.gray.compass_gray import Words, gate, state
from research.compass.tally.compass_tally import Board, decode, depth, evolve, rank
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


def stretch(n):
    if n < 0:
        raise ValueError("negative rank")
    return 9*n+8


def clock(n):
    return rank(stretch(n))


def top(j):
    if j < 0:
        raise ValueError("negative address")
    return (1 << j)-1


def step(u):
    j = depth(u.index())
    k = j+int(not (u.bit(j) or u.bit(j+1)))
    mask = 1 << (k//2)
    return Words(u.x, u.y ^ mask) if k % 2 else Words(u.x ^ mask, u.y)


def trial(n, p):
    return n+1+(p << (depth(n)+1))


def _tag(q, j, date):
    """One tap of the reference orbit, reducing by its proved period."""
    ticks = 1+q.P*(date % (1 << (j+4)))
    return evolve(int(q.header[::-1], 2) << q.distance(j+3), ticks) & 1


@lru_cache(maxsize=128)
def slots(q, j):
    """One fixed pair of offsets for a board and address, in time units P."""
    unit = (top(j)+1)*2
    origin = clock(1 << j)-16*unit
    b = [_tag(q, j, origin+r*unit) for r in range(4)]
    b += [1-v for v in b]
    changes = [b[i] ^ b[i+1] for i in range(4)]
    k, = (i for i in range(4) if changes.count(changes[i]) == 1)
    a, z = (k, k+1) if changes[k] else (k+1, k+4)
    if b[a]:
        a, z = a+4, z+4
    return (16-a)*unit, (16-z)*unit


def tag_dates(q, n, p):
    end = clock(trial(n, p))
    a, b = slots(q, depth(n))
    return end-a, end-b


def tag_pair(q, n, p=0):
    """Reference readings at the candidate, independent of any later command."""
    return tuple(_tag(q, depth(n), t) for t in tag_dates(q, n, p))


def read(row, length, precision):
    a, scaled, data = decode(row, 0, length, precision)
    if a != Board(0, data).cap() or scaled % 9 != 8:
        raise ValueError("expected a command boundary")
    return state(scaled//9), data


def install(q, n, left):
    """Exact suffix of the patch. Rays below left cannot affect this replay."""
    end = q.distance()+len(q.header)
    ticks = q.P*clock(n)+1
    raw = evolve(int(q.header[::-1], 2) << (q.distance()-left), ticks)
    return Row(f"{raw:0{end-left}b}"[::-1], left)


@dataclass(frozen=True)
class Record:
    tick: int
    words: Words
    first: int
    samples: tuple
    target: int
    result: Words
    next_tick: int


def replay(u, steps, data="", backend="auto"):
    """Check a sequence of observed gates and returns on a single ordinary orbit."""
    if steps < 1:
        raise ValueError("need at least one command")
    q = Board(0, data)
    base = u.index()
    path = [base]
    for _ in range(steps):
        path.append(step(state(path[-1])).index())
    precision = stretch(path[-1]).bit_length()
    left = q.ray(precision+1)
    end = q.distance()+len(q.header)
    windows = set()

    def tick(n):
        return q.P*(clock(n)-clock(base))

    def entry(n):
        t = tick(n)
        return t, t+left, end-left

    def output(n, j):
        g = gate(q, j)
        t = tick(n)+g.delay
        return t, t+g.target, 1

    def samples(n, p):
        r = q.ray(depth(n)+3)
        a, b = tag_dates(q, n, p)
        return tuple((t, t+r, 1) for t in
                     (q.P*(s-clock(base)) for s in (a, b)))

    # The predicted states plan the measurement windows only.
    for n, dest in zip(path, path[1:]):
        j = depth(n)
        windows.update((entry(n), output(n, j), *samples(n, 0)))
        if dest != n+1:
            m = n+(1 << j)
            windows.update((entry(m), output(m, j+1), *samples(n, 1)))
    windows.add(entry(path[-1]))
    windows = sorted(windows)
    used, raw = sample(install(q, base, left), windows, backend)
    trace = dict(zip(windows, raw))

    def snapshot(n):
        row = Row(trace[entry(n)], left)
        if read(row, len(data), precision) != (state(n), data):
            raise AssertionError(("decode", n, row))
        return row

    def check_write(n, j, row):
        g = gate(q, j)
        before = row[g.target]
        written = int(trace[output(n, j)])
        if not (row[q.ray(j)] == row[g.selector] == 1 and written == 1-before
                and before ^ g.bias == state(n).bit(j)):
            raise AssertionError(("receiver", n, j, before, written))
        return written ^ g.bias

    log = []
    for n, dest in zip(path, path[1:]):
        row = snapshot(n)
        j = depth(n)
        written = check_write(n, j, row)
        pairs = []
        for p in range(2):
            a, b = samples(n, p)
            if not tick(n) < a[0] < b[0] < tick(trial(n, p)):
                raise AssertionError(("times", n, a, b))
            pairs.append(trace[a]+trace[b])
            if trace[a] == trace[b]:
                break
        if pairs[-1] not in ("00", "11") or trial(n, p) != dest:
            raise AssertionError(("return", n, pairs))
        if p != int(not (u.bit(j) or u.bit(j+1))):
            raise AssertionError(("decision", n, pairs))
        if p:
            m = n+(1 << j)
            middle = snapshot(m)
            if not (middle[q.ray(j+1)] == middle[gate(q, j+1).selector] == written == 1
                    and tick(n+1) <= tick(m) < output(m, j+1)[0] < tick(dest)):
                raise AssertionError(("handoff", n, m))
            written = check_write(m, j+1, middle)
        out = state(dest)
        if written != out.bit(j+p) or out != step(u):
            raise AssertionError(("commit", n, j, p, out))
        log.append(Record(tick(n), u, j, tuple(pairs), j+p, out, tick(dest)))
        u = out
    snapshot(path[-1])
    return used, log


@dataclass(frozen=True)
class Comparison:
    edit: tuple
    second: int
    read: int
    ray: int
    stop: tuple
    adjacent_xor: tuple


def compare(j, data="", backend="auto"):
    """Change just the completed two-input gate before a later stop in another command."""
    q = Board(0, data)
    n, b, c = top(j), top(j+2), top(j+3)
    if step(state(n)).index() > b or step(state(b)).index() <= c:
        raise AssertionError("invalid crest interval")
    g = gate(q, j+3)
    r = q.ray(j+3)
    high = q.distance()-2
    left = min(r-1, g.target)
    initial = install(q, n, left)
    first, last = (q.P*(d-clock(n)) for d in tag_dates(q, n, 0))
    entry = q.P*(clock(b)-clock(n))
    t = q.P*(clock(c)-clock(n))
    edit = last, last+r
    windows = [(first, first+r, 1), (*edit, 1), (t, t+left, high+2-left),
               (t+1, t+r, 1), (t+g.delay, t+g.delay+g.target, 1)]
    stops, xor = [], []
    for change in (None, edit):
        used, bits = sample(initial, windows, backend, flip=change)
        row = Row(bits[2], left)
        if bits[:2] != ["0", "1"] or cone(row, r+1, high+2) != "0"*(high-r-1)+"11":
            raise AssertionError(("gate or gap", j, bits))
        stops.append(row[r])
        xor.append(int(bits[3]) ^ row[r-1])
        if change is None and (row[g.selector] != 1 or int(bits[4]) == row[g.target]):
            raise AssertionError(("ordinary relay", j, bits))
    if stops != [1, 0] or xor != stops:
        raise AssertionError(("edit", stops, xor))
    return used, Comparison(edit, entry, t, r, tuple(stops), tuple(xor))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=0)
    parser.add_argument("y", type=int, nargs="?", default=0)
    parser.add_argument("--steps", type=int, default=4)
    parser.add_argument("--data", default="")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--compare", type=int, metavar="J")
    args = parser.parse_args()
    if args.compare is not None:
        used, event = compare(args.compare, args.data, args.backend)
        print(used, event)
        return
    used, log = replay(Words(args.x, args.y), args.steps, args.data, args.backend)
    print(used)
    print("tick  X Y  rank  first  samples  target  newX newY  return")
    for e in log:
        print(e.tick, e.words.x, e.words.y, e.words.index(), e.first,
              "/".join(e.samples), e.target, e.result.x, e.result.y, e.next_tick)


if __name__ == "__main__":
    main()
