"""Trace the live prefix and the selected parity gate of a wide capture.

The huge left receiver is specified by capture.Station. This command
checks the source, live comparisons and the input to the receiver.
For a direct replay through the stationary pulses run capture.py.
"""
import argparse

from research.general.capture.capture import Station
from research.general.ruler.ruler import PERIOD
from research.general.tapped_flow.tapped_flow import Orbit, show


class Experiment:
    def __init__(self, program=(), depth=0, mode="raw"):
        if depth < 0 or mode not in ("raw", "operations"):
            raise ValueError("invalid depth or mode")
        self.n = len(program)
        self.board = Orbit(self.n+depth+1)
        self.width = 2*(depth+1)
        self.cycle = 1 << self.width
        self.mode = mode
        self.program = tuple(program)
        self.phase = self.board.place(self.program, program=True)
        self.unit = 35*4**self.n
        self.values = tuple(self.value(i) for i in range(self.cycle))
        self.index = {v: i for i, v in enumerate(self.values)}
        assert len(self.index) == self.cycle

    def value(self, i):
        k = self.phase+self.unit*i
        if self.mode == "raw":
            return self.board.bits(k)[2*self.n:-1]
        events = self.board.walk(k)
        assert tuple(e.decision.active for e in events[:self.n]) == self.program
        return tuple(b for e in events[self.n:] for b in (e.decision.active, e.decision.delayed))

    def register(self, i):
        return self.board.bits(self.phase+self.unit*i)[-1]

    def delta(self, i):
        return self.register(i) ^ self.register(i+1)

    def relation(self, lag, value):
        return self.delta(self.index[tuple(value)]+lag)

    def distinguish(self, x, y):
        if x == y:
            raise ValueError("use distinct words")
        return next(lag for lag in range(self.cycle)
                    if self.relation(lag, x) != self.relation(lag, y))

    def trace(self, first, count, lag, loops=0):
        offset = first+self.register(first+lag)*self.cycle
        assert self.register(offset+lag) == 0
        parity = 0
        records = []
        for m in range(count):
            w = self.value(offset+m)
            assert w == self.value(first+m)
            v = self.relation(lag, w)
            assert v == self.delta(offset+m+lag)
            parity ^= v
            assert self.register(offset+m+lag+1) == parity
            records.append((m, show(w), v, parity))
        steps = lag+count+2*self.cycle*loops
        assert self.register(offset+steps) == parity
        return records, parity, Station(PERIOD*self.unit*steps)

    def pair(self, target, first, count, loops=0):
        if self.width != 2 or not 0 <= count <= 4:
            raise ValueError("pair queries need depth zero and count at most four")
        d = [self.delta(m) for m in range(4)]
        bias = int(sum(d) == 3)
        r, = [i for i, x in enumerate(d) if x != bias]
        lag = (r-self.index[tuple(target)]) % 4
        offset = first+(self.register(first+lag) ^ (bias & count))*4
        parity = bias & count
        hits = []
        for i in range(12):
            candidate = self.value(offset+i)
            assert candidate == self.value(first+i)
            test = candidate == tuple(target)
            assert self.delta(offset+i+lag) == test ^ bias
            if i < count and test:
                hits.append(i)
            if i < count:
                parity ^= self.delta(offset+i+lag)
        assert self.register(offset+lag+count+8*loops) == parity == int(bool(hits))
        return lag, hits, Station(PERIOD*self.unit*(lag+count+8*loops))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--program", default="")
    p.add_argument("--mode", choices=("raw", "operations"), default="raw")
    p.add_argument("--depth", type=int, default=0)
    p.add_argument("--count", type=int, default=3)
    p.add_argument("--first", type=int, default=0)
    p.add_argument("--loops", type=int, default=0)
    p.add_argument("--lag", type=int, default=0)
    p.add_argument("--pair", choices=("00", "01", "10", "11"))
    p.add_argument("--separate", nargs=2)
    a = p.parse_args()
    if min(a.count, a.first, a.loops, a.lag, a.depth) < 0 or set(a.program)-set("01"):
        p.error("use nonnegative arguments and a binary program")
    if a.pair and (a.depth or a.count > 4):
        p.error("--pair requires depth zero and at most four trials")
    exp = Experiment(tuple(map(int, a.program)), a.depth, a.mode)
    if a.pair:
        lag, hits, station = exp.pair(tuple(map(int, a.pair)), a.first, a.count, a.loops)
        print(f"lag {lag}, matches at candidate indices {hits}")
        bit = bool(hits)
    else:
        lag = a.lag
        if a.separate:
            if (a.separate[0] == a.separate[1] or
                    any(len(w) != exp.width or set(w)-set("01") for w in a.separate)):
                p.error(f"choose two distinct {exp.width}-bit words")
            lag = exp.distinguish(*(tuple(map(int, w)) for w in a.separate))
        print(f"lag {lag}")
        records, bit, station = exp.trace(a.first, a.count, lag, a.loops)
        print("round  tuple  test  parity")
        for n, w, v, q in records:
            print(f"{n:5}  {w}  {v:4}  {q:6}")
    print(f"receiver input {int(bit)} at tick {station.ticks}")
    print(f"predicted first pulse {station.first}" if bit else "predicted silence")


if __name__ == "__main__":
    main()
