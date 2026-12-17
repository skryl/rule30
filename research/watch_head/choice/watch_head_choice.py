"""Read the previous write while updating one of two Rule 30 records."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head.contact.watch_head_contact import Source, replay as replay_scan


@dataclass(frozen=True)
class State:
    a: int
    y: int
    z: int
    w: int

    def __post_init__(self):
        if {self.a, self.y, self.z, self.w} - {0, 1}:
            raise ValueError("the four registers must be bits")

    @property
    def chosen(self):
        return -7 if self.a else -8

    @property
    def neighbor(self):
        return -8 if self.a else -7

    @property
    def read(self):
        return self.w ^ (self.z if self.a else self.y)

    @property
    def command(self):
        v = self.z ^ self.w
        return self.y & v if self.a else self.y | v

    def next(self, period):
        data = self.read if period == 32 else self.w ^ (self.a | int(self.y == self.z))
        return State(1-self.a, self.y ^ self.a, self.z ^ (1-self.a), data)

    def lag(self, period):
        return 32 if period == 32 else (6 if self.a else 8)

    def bits(self, period):
        if period == 16:
            fixed = (0, 1, 2)
        elif period == 32:
            fixed = (-4, -3, -2, 5, 7, 8, 9)
        else:
            raise ValueError("period must be 16 or 32")
        data = {-9: self.w, -8: self.z, -7: self.y, control(period): self.a}
        return "".join(str(data.get(i, int(i in fixed))) for i in range(-9, fixed[-1]+1))

    def row(self, period=32, lower="", left="0"):
        return Row(binary(lower) + self.bits(period), -9-len(lower), left)


def control(period):
    return -5 if period == 16 else -6


def replay(state, period=32, rounds=8, lower="", left="0", backend="auto"):
    """Compare the recurrence with direct windows on one ordinary orbit."""
    if rounds < 1:
        raise ValueError("positive round count required")
    row = state.row(period, lower, left)
    aux = row[-10]
    checks, trace = [], []
    for n in range(rounds+1):
        tick = n*period
        trace.append(state)
        data = state.bits(period) + "00"
        if period == 32:
            data = str(aux) + data
        checks.append((tick, tick-(10 if period == 32 else 9), data))
        if n < rounds:
            read = tick+state.lag(period)
            checks.append((read, read-9, str(state.read)))
            aux ^= state.command
            state = state.next(period)
    used, raw = sample(row, [(t, j, len(w)) for t, j, w in checks], backend)
    for (t, j, w), obs in zip(checks, raw, strict=True):
        if w != obs:
            raise AssertionError(("unexpected cells", t, j, w, obs))
    return used, trace


def scan(b, launches=16, backend="auto"):
    """Check the four-round decision and the unbounded scan on the same input."""
    s = State(1, b, 1, b)
    used, trace = replay(s, 32, 4*launches, backend=backend)
    for n in range(launches):
        if trace[4*n+2:4*n+5] != [State(1, 1-b, 0, 0), State(0, b, 0, 0), s]:
            raise AssertionError(("launch sequence", n))
    # The carry checker uses the same initial word translated by +9.
    source = Source(s.bits(32), 128)
    other, visits = replay_scan(source, launches, backend)
    if used != other or source.site-9 != (-9 if b else -8):
        raise AssertionError("inconsistent launch")
    return used, visits


def parse(data):
    if len(binary(data)) != 4:
        raise ValueError("supply four bits in A,Y,Z,W order")
    return State(*map(int, data))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1100", help="A,Y,Z,W")
    parser.add_argument("--period", type=int, choices=(16, 32), default=32)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--lower", default="")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--scan", type=int, choices=(0, 1))
    args = parser.parse_args()
    if args.scan is not None:
        used, visits = scan(args.scan, args.rounds, args.backend)
        print(f"{used}, launch ray {-8-args.scan}, {len(visits)} verified visits")
        return
    used, trace = replay(parse(args.bits), args.period, args.rounds, args.lower,
                         backend=args.backend)
    print(f"{used}, {args.period}-tick sweeps")
    print("tick   A Y Z W   write  read   read tick   read result")
    for n, s in enumerate(trace[:-1]):
        tick = args.period*n
        print(f"{tick:4d}   {s.a} {s.y} {s.z} {s.w}    {'Y' if s.a else 'Z'}"
              f"      {'Z' if s.a else 'Y'}       {tick+s.lag(args.period):4d}          {s.read}")


if __name__ == "__main__":
    main()
