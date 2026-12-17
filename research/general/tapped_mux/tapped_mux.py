"""Follow two ordinary borrow instructions through two later write decisions."""
import argparse
from dataclasses import dataclass

from research.general.tapped import interleave
from research.general.ruler.ruler import B, DEFECT, evolve, packed

LOW = 0x231
HIGH = {1: 0x02E, 0: 0x76D}
SHORT = 1536
LONG = SHORT*16
PERIOD = LONG*16
FIRST = 350340
LAG = LONG//2
SITES = {"low": (-4, -6, -8, -10), "high": (-12, -15, -18, -19)}
MASK = (1 << 60)-1
# In the x-t frame the right tail beyond j=19 is unaffected. At twelve
# ticks each B tile returns. Forty cells supply more than twelve steps.
GUARDS = tuple((evolve(packed(B*4), p) & ((1 << 40)-1)) << 60 for p in range(12))


@dataclass(frozen=True)
class Window:
    """Exactly the sixty bits at offsets -40 through 19 in the moving frame."""

    time: int
    bits: int

    def read(self, j):
        if not -40 <= j < 20:
            raise IndexError(j)
        return self.bits >> (40+j) & 1

    def change(self, j):
        self.read(j)
        return Window(self.time, self.bits ^ (1 << (40+j)))

    def put(self, j, v):
        return self.change(j) if self.read(j) != v else self

    def pair(self, name):
        a, b, d, z = (self.read(j) for j in SITES[name])
        return a | (d << 1), b | (z << 1)

    def after(self, ticks):
        if ticks < 0:
            raise ValueError("negative time")
        x = self.bits
        guard = GUARDS[self.time % 12]
        for _ in range(ticks//12):
            x = evolve(x | guard, 12) & MASK
        if ticks % 12:
            x = evolve(x | guard, ticks % 12) & MASK
        return Window(self.time+ticks, x)

    def walk(self, name, program, rounds):
        row = self
        interval = LONG if name == "high" else SHORT
        for _ in range(rounds):
            yield row
            new = row.after(interval)
            assert new.pair(name) == interleave.step(program, *row.pair(name))
            row = new
        yield row


SEED = Window(0, packed(B*2+DEFECT))


def targets(w):
    return w.read(-18), w.read(-19)


def branch(pre):
    """One unedited path and local comparisons at each stage."""
    x, y = pre.pair("low")
    assert x == 0 and y in (0, 2)
    issued = pre.after(SHORT)
    assert issued.pair("low") == interleave.step(LOW, x, y) == (3, (y-1) % 4)
    b = issued.read(-10)
    assert b == 1-pre.read(-10)
    assert issued.pair("high") == (3, 0)
    written = issued.after(LONG)
    assert targets(written) == (1-b, 1-b)
    assert written.pair("high") == interleave.step(HIGH[b], 3, 0)
    reverse = issued.change(-10).after(LONG)
    assert targets(reverse) == (b, b)
    assert reverse.pair("high") == interleave.step(HIGH[1-b], 3, 0)

    # R reads exactly one destination, even when both stores are changed.
    for d in (0, 1):
        for z in (0, 1):
            w = written.put(-18, d).put(-19, z)
            for lag in (10, 26):
                assert w.after(lag).read(-20) == 1-(d if b else z)
    read = written.after(26)
    assert read.read(-20) == b
    assert (read.read(-18), read.read(-19), read.read(-21)) == (1, 0, 1)
    assert reverse.after(26).read(-20) == 1-b
    assert read.after(1).read(-21) == 1-b
    assert read.change(-20).after(1).read(-21) == b
    send = read.after(2)
    assert send.read(-22) == read.read(-22) ^ b
    assert send.read(-22) != read.change(-20).after(2).read(-22)
    receive = send.after(PERIOD)
    assert receive.read(-23) == send.read(-23) ^ (1-send.read(-22))
    assert receive.read(-23) != send.change(-22).after(PERIOD).read(-23)
    if read.read(-22) == 0:
        assert read.read(-23) == send.read(-23)
        assert receive.read(-23) == read.read(-23) ^ (1-b)
    return pre, issued, written, read, send, receive


def replay(k=0):
    """The two commands are consecutive half-round phases on one orbit."""
    if k < 0:
        raise ValueError("negative cycle")
    a = SEED.after(FIRST+PERIOD*k)
    b = a.after(LAG)
    left, right = branch(a), branch(b)
    assert (left[1].bits ^ right[1].bits) >> 20 == 1 << 10
    for s, event in ((1, left), (0, right)):
        assert event[1].read(-10) == s
        assert event[3].read(-22) == k % 2
    return left, right


def selected(k=0):
    """Show the two continuing instruction tables and one-cell interventions."""
    x, y = replay(k)
    for event, b in ((x, 1), (y, 0)):
        launch = event[1]
        other = launch.change(-10)
        a = list(launch.walk("high", HIGH[b], 16))
        c = list(other.walk("high", HIGH[1-b], 16))
        assert (a[0].bits ^ a[-1].bits) >> 20 == 0
        assert (c[0].bits ^ c[-1].bits) >> 20 == 0
        for u, v in zip(a, c):
            yield u.time, b, u.pair("high"), v.pair("high")


def six():
    """An earlier borrow selects A18 or A7B at the same high-register sites."""
    ordinary = SEED.after(4260)
    for row, op in ((ordinary, 0xA18), (ordinary.change(-6), 0xA7B)):
        trace = [w.pair("high") for w in row.walk("high", op, 16)]
        assert trace[0] == trace[-1] == (2, 0) and len(set(trace)) == 16
        yield op, trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cycle", type=int, default=0)
    parser.add_argument("--programs", action="store_true")
    parser.add_argument("--early", action="store_true")
    args = parser.parse_args()
    if args.early:
        for op, trace in six():
            print(f"{op:03X}", " ".join(f"{x}{y}" for x, y in trace))
    elif args.programs:
        print("    tick  selector  ordinary    flipped")
        for t, b, a, c in selected(args.cycle):
            print(f"{t:8d}  {b:8d}    {a}    {c}")
    else:
        for pre, issue, write, read, send, end in replay(args.cycle):
            b = issue.read(-10)
            print(f"{pre.time:8d}   X,Y={pre.pair('low')}")
            print(f"{issue.time:8d}   X,Y={issue.pair('low')}   selector {b}   program {HIGH[b]:03X}")
            print(f"{write.time:8d}   D,Z={targets(issue)} → {targets(write)}")
            print(f"{read.time:8d}   R={read.read(-20)}")
            print(f"{send.time:8d}   tap 10   {read.read(-22)} → {send.read(-22)}")
            print(f"{end.time:8d}   tap 11   {send.read(-23)} → {end.read(-23)}")
            print()
