"""A transfer loop with eight running labels and increasing mass on one Rule 30 orbit."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.double.live.double_live import detector
from research.double.live_transfer.double_live_transfer import State, control, cue
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

TILE = 0x6746FD639A036AFBD4978ED6C51BEEAF2CBC355
PERIOD = f"{TILE:0155b}"[::-1]
STROBE = 310


def install(x, y):
    """Encode the raw trains followed by the ten-tick quiet clock."""
    if min(x, y) < 0:
        raise ValueError("expected natural registers")
    b = "1"*x + "10" + "10"*x + "10"*y + "10"
    c = "11"*x + "1"*y + "111"
    end = 64*(3*x+2*y+6)
    size = 31*(end//2)
    line = (1 << size)-1
    for train, offset in ((b, 57), (c, 59)):
        for k, bead in enumerate(train):
            if bead == "1":
                line ^= 1 << (64*k+offset)
    for tick in range(end+9, size, 10):
        line ^= 1 << tick

    # Invert the center column to reconstruct site zero, then -1, -2, ...
    u, v = line, line ^ (line >> 1)
    left = []
    for _ in range(size):
        left.append("1" if u & 1 else "0")
        u, v = v, (v >> 1) ^ (u | v)
    return Row("".join(reversed(left)), 1-size, left=PERIOD)


def step(state):
    """Independent source transition for Ladder.program."""
    pc, x, y = state
    if pc == "boost":
        return State("grow", x+1, y)
    if pc == "grow":
        return State("drain", x+1, y)
    nxt = state.step()
    return State("boost", nxt.x, nxt.y) if nxt.pc == "grow" else nxt


def first(pc, at):
    """Read the fixed-stage registers from center samples at future offsets."""
    def missing(start, stride=64):
        k = 0
        while not at(start+stride*k):
            k += 1
        return k

    if pc == "grow":
        return State("boost", 2*missing(62, 128)-1, 0)
    if pc == "stop":
        return State("stop", 2*missing(126, 128), 0)
    inc = int(pc.startswith("add"))
    if pc in ("drain", "addY"):
        x = missing(121+63*inc)
        span = missing(59-inc)
        return State(pc, x, span-2*x-3-2*inc)
    b = int(pc[-1])
    y = missing(121+63*inc)
    pairs = missing(55-inc+64*b, 128)
    return State(pc, 2*pairs+b-2*y-2-2*inc, y)


class Fixed(NamedTuple):
    tick: int
    state: State
    sensor: int
    alarm: bool


def front(row, backend="auto"):
    """Follow the five physical taps and continuously check the first alarm."""
    end = 2*len(row.data)//31
    _, trace = sample(row, ((t, -121, 124) for t in range(end+11)), backend)
    due, visits = 0, []
    for t, cells in enumerate(trace):
        alarm = cells[-67:] == detector(False)
        if t == due:
            here = Row(cells, -121)
            pc = control(here)
            state = first(pc, lambda d: int(trace[t+d][121]))
            visits.append(Fixed(t, state, here[-121], alarm))
            if (pc == "stop") != alarm:
                raise AssertionError(("first alarm", t, pc))
            due = None if pc in ("grow", "stop") else t+cue(here)[1]
        elif alarm:
            raise AssertionError(("unexpected alarm", t))
    if due is not None:
        raise ValueError("fixed stage did not finish")
    return visits


class Tap(NamedTuple):
    site: int
    period: int
    bits: bytes

    def at(self, tick):
        k = tick % self.period
        return (self.bits[k//8] >> (k % 8)) & 1


class Ladder:
    """Exact moving columns, computed from the blank right half toward the left.

    A column complements over a period of the higher suffix exactly if
    its input has odd weight there. These are the successive dyadic rays.
    The explicit level cap bounds memory in this exponential replay.
    """
    def __init__(self, row, max_level=25):
        if row.start + len(row.data) != 1 or row.right != "0":
            raise ValueError("expected an installation ending at zero")
        if max_level < 0:
            raise ValueError("expected a nonnegative level limit")
        self.row = row
        self.max_level = max_level
        self.taps = []
        self.site = 0
        self.period = 1
        self.one = self.two = 0

    def _extend(self):
        # Input w[t] is the OR of the two columns immediately to the right.
        t, u, v = self.period, self.one, self.two
        mask = (1 << t)-1
        w = u | v
        double = w.bit_count() % 2
        # Parallel prefix XOR. Time zero is the low bit.
        shift = 1
        while shift < t:
            w ^= (w << shift) & mask
            shift *= 2
        col = ((w << 1) & mask) ^ (mask if self.row[self.site] else 0)
        if double:
            col |= (col ^ mask) << t
            u |= u << t
            self.period *= 2
            # Strobing by 310 skips just the first doubling, at period two.
            if self.period >= 4:
                bits = col.to_bytes((self.period+7)//8, "little")
                self.taps.append(Tap(self.site, self.period, bits))
        self.one, self.two = col, u
        self.site -= 1

    def tap(self, i):
        if not 0 <= i <= self.max_level:
            raise ValueError(f"tap {i} exceeds level limit {self.max_level}")
        while i >= len(self.taps):
            self._extend()
        return self.taps[i]

    def pick(self, tick, lo, n):
        """Find a positive delay and a gate from raw data for the next total."""
        if n < 3 or not n % 2:
            raise ValueError("expected an odd total at least three")
        high = 2*n+2
        for i in range(max(n, lo+1), self.max_level-n):
            p = 1 << i
            if high >= p:
                continue
            tap = self.tap(i)
            run = 0
            # The start of the high block must be within one full period.
            for s in range(1, 2*p+high+2):
                if tap.at(tick+STROBE*s):
                    run += 1
                elif run <= high:
                    run = 0
                else:
                    start = s-high-1
                    # Reserve the entire unary word by period doubling.
                    for j in range(n+1):
                        at = tick+STROBE*(start+high+p)
                        if self.tap(i+1+j).at(at) != (j < n):
                            start += 2*p*(1 << j)
                    return i, tick+STROBE*start
        raise ValueError(f"no suitable gate within level limit {self.max_level}")

    def observe(self, tick, i):
        """Read one moving checkpoint with no past label or register values."""
        tap = self.tap(i)
        out = tap.at(tick)
        p = 1 << i
        for k in range(p):
            if tap.at(tick+STROBE*(k+1)) != out:
                break
        else:
            raise AssertionError("dyadic complement missing")
        end = tick+STROBE*(k+p*out)
        n = 0
        while n < i and self.tap(i+1+n).at(end):
            n += 1
        if not 3 <= n <= i or n % 2 != 1 or k > 2*n+2*out:
            raise ValueError("invalid moving checkpoint")
        a, b = k//2, n-(k+1)//2
        if not out:
            state = State(("addX" if k % 2 else "back")+str(b % 2), b, a)
        elif k == 2*n+2:
            state = State("boost", n-2, 0)
        elif k == 2*n+1:
            state = State("grow", n-1, 0)
        else:
            state = State("addY" if k % 2 else "drain", a, b)
        return Moving(tick, i, state, n, out, out ^ tap.at(tick+STROBE))

    def route(self, visit):
        """A falling edge reuses this ray. A rising edge starts gate search."""
        tick, i, _, n, out, flag = visit
        if not flag:
            return i, tick+STROBE
        if out:
            return i, tick+STROBE*((1 << i)-2*n)
        return self.pick(tick, i, n+2)


class Moving(NamedTuple):
    tick: int
    level: int
    state: State
    total: int
    out: int
    flag: int


def replay(row, rounds, backend="auto", max_level=25):
    """Read both stages, stopping at empty Y on the last requested round."""
    if rounds < 0:
        raise ValueError("expected a nonnegative round count")
    early = front(row, backend)
    last = early[-1]
    if last.alarm or not rounds:
        return early, []
    ladder = Ladder(row, max_level)
    i, tick = ladder.pick(last.tick, 0, last.state.x+2)
    late = []
    while rounds:
        visit = ladder.observe(tick, i)
        late.append(visit)
        if visit.flag and not visit.out:
            rounds -= 1
            if not rounds:
                break
        i, tick = ladder.route(visit)
    return early, late


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("x", type=int)
    p.add_argument("y", type=int)
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument("--max-level", type=int, default=25)
    args = p.parse_args()
    early, late = replay(install(args.x, args.y), args.rounds, max_level=args.max_level)
    for v in early:
        print(v.tick, "fixed", *v.state, "sensor", v.sensor, "alarm", int(v.alarm))
    for v in late:
        print(v.tick, "level", v.level, *v.state, "direction", v.out, "flag", v.flag)


if __name__ == "__main__":
    main()
