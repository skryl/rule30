"""Physical header selection between direct and staged Rule 30 counter updates."""

import argparse
from dataclasses import dataclass

from research.compass.chime.compass_chime import Line, _write, phase, ray, scan, span
from research.compass.gray.compass_gray import Words, state
from research.compass.radix.compass_radix import active, path, rank, recover
from research.compass.sweep.compass_sweep import Event, Stage
from research.compass.tally.compass_tally import Board, calibration


def header(mode):
    if mode not in (0, 1):
        raise ValueError("mode must be zero or one")
    return "0110110" if mode else "1000110"


def program(x):
    if x < 0:
        raise ValueError("negative upper count")
    return (0,) if x % 2 else ()


def entry(p, c):
    return rank((1,)+tuple(p), c)


def index(mode, p, x, i):
    if min(x, i) < 0 or mode not in (0, 1):
        raise ValueError("invalid counter, index, or mode")
    if mode:
        return 2*x+i
    base = 2*(x+i)
    h = entry(p, base) >> 3
    return base + (h & 1)


def values(n):
    total, _ = recover(n)
    return Words(total//2, 1-((n ^ (n >> 1)) & 1))


def board(line):
    """Reconstruct the effective header before scanning, including on edited rows."""
    data = "".join(str(line.bit(255, j)) for j in range(1, 8))
    return Board(0, data)


def stage(view):
    j = scan(view)
    q = view.q
    pulse = q.P << j
    latch = view.bit(pulse, ray(q, j+1))
    bias = calibration(q.header, q.distance(j+2), 2*pulse+1)
    peer = view.bit((9+6*bias)*pulse, ray(q, j+2))
    promote = (view.bit(7*pulse, ray(q, 2)) if j == 0 else peer if active(j) else 1)
    return Stage(view.offset, j, latch, peer, promote)


@dataclass(frozen=True)
class Window:
    line: Line
    offset: int
    q: Board

    def bit(self, t, r):
        return self.line.bit(t+self.offset, r)


def observe(line):
    """Reconstruct the header and scan until the first physical stop decision."""
    q = board(line)
    offset, stages = 0, []
    while True:
        s = stage(Window(line, offset, q))
        stages.append(s)
        pulse = q.P << s.address
        if not s.promote:
            mark = offset+29*pulse
            value = line.bit(mark, ray(q, s.address+1))
            end = 2*offset+q.P*span(s.address, False)
            return q, Event(line.tick, tuple(stages), line.tick+mark, value, line.tick+end)
        offset += (33+16*s.address)*pulse


def check(line, q, event, n, v, mode):
    """Separate verification from the physical measurements."""
    if q.data != header(mode):
        raise AssertionError(("header", q))
    k = event.path[-1]
    g = n ^ (n >> 1)
    if (event.path != tuple(j for j in range(k+1) if not (n >> j) & 1)
            or v != n ^ ((2 << k)-1) or event.next_tick-line.tick != q.P*(phase(v)-phase(n))
            or event.value != ((v ^ (v >> 1)) >> k) & 1):
        raise AssertionError(("transition", event, n, v))
    if event.path[0] != 0 or mode:
        if path(n) != event.path:
            raise AssertionError(("ordinary path", n, event))
    elif len(event.path) > 1 and path(n+1) != event.path[1:]:
        raise AssertionError(("nested path", n, event))
    for s in event.stages:
        j = s.address
        old, peer = (g >> j) & 1, (g >> (j+1)) & 1
        go = (peer ^ old if j == 0 and not mode else peer if active(j) else 1)
        if (s.latch, s.peer, s.promote) != (1-old, peer, go):
            raise AssertionError(("gate", s, n))
        if _write(line, j, s.offset) != (old, s.latch):
            raise AssertionError(("receiver", s, n))


def replay(mode, x=0, steps=1, backend="auto", p=None):
    if steps < 1:
        raise ValueError("positive sample count required")
    p = program(x) if p is None else tuple(p)
    n = entry(p, 2*x)
    if n % 8 != 6:
        raise ValueError("the two programs must start with an even upper rank")
    line = Line(state(n), header(mode))
    log = []
    for i in range(steps):
        q, event = observe(line)
        v = entry(p, index(mode, p, x, i+1))
        check(line, q, event, n, v, mode)
        log.append((event, n, v))
        line.advance(event.next_tick)
        n = v
    if board(line) != line.q:
        raise AssertionError("last header")
    return line.verify(backend), log


@dataclass(frozen=True)
class Comparison:
    mode: int
    rank: int
    initial: int
    gate: int
    edited: int
    short: bool
    edited_short: bool


def compare(mode, x=0, backend="auto", ternary=False):
    """Change only site 3 at time zero. No later decoded state is assigned."""
    p = program(x)
    n = track(mode, p, x, 0) if ternary else entry(p, 2*x)
    clean = Line(state(n), header(mode))
    other = Line(state(n), header(1-mode))
    changed = Line(state(n), header(mode), flip=(0, 3))
    left = sum(clean.bit(0, j) << (j+18) for j in range(-18, 9))
    right = sum(other.bit(0, j) << (j+18) for j in range(-18, 9))
    if left ^ right != 1 << 21:
        raise AssertionError(("suffix", left, right))
    a, b, c = (stage(Window(line, 0, board(line))) for line in (clean, other, changed))
    signal = mode if ternary else 1-mode
    if (b != c or board(changed) != board(other) or
            (a.address, b.address, a.promote, c.promote) != (0, 0, signal, 1-signal)):
        raise AssertionError(("edited comparison", a, b, c))
    for line, expected in ((clean, signal), (other, 1-signal), (changed, 1-signal)):
        if line.bit(14336, -18) != expected:
            raise AssertionError("wrong physical reading")
    used = clean.verify(backend)
    other.verify(backend)
    changed.verify(backend)
    return used, Comparison(mode, n, clean.bit(0, 3), a.promote, c.promote,
                            not a.promote, not c.promote)


def track(mode, p, x, i):
    if mode not in (0, 1) or min(x, i) < 0:
        raise ValueError("invalid counter, index, or mode")
    r, j = divmod(i, 6)
    z = x+2*r
    a, b, c = ((entry(p, 2*t) >> 3) << 3 for t in (z, z+1, z+2))
    if a & 8:
        raise ValueError("need even initial upper rank")
    return (a+2, b+5 if mode else a+3, b+6 if mode else b+4, b+7, c, c+1)[j]


def triple(n):
    h = n >> 3
    x = values(8*h+(0 if h & 1 else 6)).x
    g = n ^ (n >> 1)
    return x, g & 1, (g >> 1) & 1


def triad(mode, x=0, steps=6, backend="auto", p=None):
    if steps < 1:
        raise ValueError("positive sample count required")
    p = program(x) if p is None else tuple(p)
    n = track(mode, p, x, 0)
    line = Line(state(n), header(mode))
    log = []
    for i in range(steps):
        q, event = observe(line)
        v = track(mode, p, x, i+1)
        check(line, q, event, n, v, mode)
        if sum(a != b for a, b in zip(triple(n), triple(v))) != 1:
            raise AssertionError(("write", n, v))
        log.append((event, n, v))
        line.advance(event.next_tick)
        n = v
    if board(line) != line.q:
        raise AssertionError("last header")
    return line.verify(backend), log


def feedback(mode, backend="auto"):
    """Edit the identified preceding output at tick 118784 and site 118766."""
    clean = Line(state(1), header(mode))
    changed = Line(state(1), header(mode), flip=(118784, -18))
    for line in (clean, changed):
        q, event = observe(line)
        if (event.path, event.mark, event.value, event.next_tick) != ((1,), 118784, 1, 133120):
            raise AssertionError(("write", event))
        line.advance(event.next_tick)
        if board(line) != q:
            raise AssertionError("changed header")
    a, b = (stage(Window(line, 0, board(line))) for line in (clean, changed))
    if (a.address, b.address, a.promote, b.promote) != (0, 0, mode, 1-mode):
        raise AssertionError(("feedback", a, b))
    used = clean.verify(backend)
    changed.verify(backend)
    return used, (event.mark, event.mark-18), a, b


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=0)
    parser.add_argument("--pairs", type=int, default=1)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--triad", action="store_true")
    parser.add_argument("--feedback", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for mode in range(2):
        if args.feedback:
            print(*feedback(mode, args.backend))
            continue
        if args.compare:
            print(*compare(mode, args.x, args.backend, args.triad))
            continue
        if args.triad:
            used, log = triad(mode, args.x, 6*args.pairs, args.backend)
            print(used, "payload", header(mode))
            print("tick  rank  X A B  addresses  continue  nextRank nextX nextA nextB  return")
            for event, n, v in log:
                print(event.tick, n, *triple(n), ",".join(map(str, event.path)),
                      "".join(str(s.promote) for s in event.stages), v, *triple(v), event.next_tick)
            continue
        used, log = replay(mode, args.x, (2+2*mode)*args.pairs, args.backend)
        print(used, "payload", header(mode))
        print("tick  rank  X Y  addresses  continue  nextRank nextX nextY  return")
        for event, n, v in log:
            u, w = values(n), values(v)
            print(event.tick, n, u.x, u.y, ",".join(map(str, event.path)),
                  "".join(str(s.promote) for s in event.stages), v, w.x, w.y, event.next_tick)


if __name__ == "__main__":
    main()
