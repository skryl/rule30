#!/usr/bin/env python3
"""A geometric countdown driving the stationary live probe."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_relay.guard.double_relay_guard import _back, _bits, _border
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import _material
from research.double_tape.infinite.double_tape_infinite import CYCLE, PRE, block
from research.double_tape.probe.double_tape_probe import CARD
from research.double_tape.probe_machine.double_tape_probe_machine import Pair
from research.double_tape.station.double_tape_station import depth
from research.double_tape.three.double_tape_three import EDGE, PERIOD, RAW
from research.double_tape.three_cycle.double_tape_three_cycle import _read, _windows, _write
from research.double_tape.three_sync.double_tape_three_sync import detector
from research.double_tape.trit.double_tape_trit import packet
from research.general.orbits.orbits import first, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row

STEP = 64640
GAP = 58176


def _header(p):
    if p not in (0, 1):
        raise ValueError("expected one stored bit")
    return RAW[1]+4096*int(p)


def _east(n, extra=None):
    size = 5+GAP*n
    data = list((_stock(-5, 101)*((size+100)//101))[:size])
    data[-2] = "0"
    if extra is not None:
        if not 0 <= extra < n:
            raise ValueError("the extra marker must come first")
        data[3+GAP*extra] = "0"
    return "".join(data), _stock(-5+size, 101)


def countdown(p, n, *, left="0", tail=None):
    """A 13-site emitter followed by a single change on the shifted stock."""
    _natural(n)
    east, right = _east(n)
    return Row(_bits(_header(p), 13)+east, -2, left, right if tail is None else tail)


def _windows_at(i, offset):
    t = STEP*i
    return [(t, offset+t-2, 18), (t+9, offset+t+7, 4), (t+11, offset+t+11, 1)]


def _reading(words):
    raw, held, bit = next(words), next(words), next(words)
    p, positive = int(raw[12]), int(raw[16])
    if (packed(raw[:12]) != RAW[1] or packed(held) != 8 or raw[17] != "1"
            or int(bit) != p ^ (1-positive)):
        raise AssertionError("broken countdown interface")
    return p, positive, int(bit)


def read(row, n, backend="auto"):
    _natural(n)
    windows = [w for i in range(n+1) for w in _windows_at(i, 0)]
    words = iter(sample(row, windows, backend)[1])
    return tuple(_reading(words) for _ in range(n+1))


@lru_cache(maxsize=2)
def _profile(p):
    """Lower edge through the full 12928-tick local return."""
    x = _header(p)
    out = []
    for t in range(12928):
        out.append(str(x & 3))
        x |= (stock(-5, t)+2*stock(-4, t)) << 13
        x = (x ^ (x >> 1 | x >> 2)) & 8191
    if x != _header(p):
        raise AssertionError("incorrect local period")
    return "".join(out)


@lru_cache(maxsize=4)
def _lower(m, pair, p, backend):
    """The marker is absent from this computation."""
    a, b = pair.commands
    d = depth(STEP*m+PERIOD+pair.period)
    target = packet(False, 0, (), backend=backend)
    # Each 16-bit block restores its predecessor after exactly eight ticks.
    # Compute the edge in pieces to avoid evolving a million-cell train.
    lookup = [_border(block(i), 8) for i in range(PRE+CYCLE)]
    edge = "".join(lookup[i if i < PRE else PRE+(i-PRE) % CYCLE] for i in reversed(range(d)))
    data = _back(target, 8*d, edge, backend) + _material(d)
    data = a.load(b.load(data, backend), backend)
    data = _back(data, PERIOD, EDGE, backend)+CARD
    return _back(data, STEP*m, _profile(p), backend) if m else data


@dataclass(frozen=True)
class Gate:
    row: Row
    m: int
    pair: Pair

    @property
    def contact(self):
        return STEP*self.m+PERIOD+self.pair.period

    @property
    def date(self):
        return self.contact+8*depth(self.contact)+PERIOD

    @property
    def station(self):
        return 2+8*depth(self.contact)

    @property
    def switch(self):
        return self.station+14-6464*self.m

    def observe(self, backend="auto"):
        t = STEP*self.m
        offset = self.station-t
        windows = [w for i in range(self.m+1) for w in _windows_at(i, offset)]
        cmds = self.pair.commands
        windows += [(t+PERIOD+u, self.station+j, w) for u, j, w in _windows(cmds, None)[0]]
        windows += [(self.date, -407, len(detector(0)))]
        words = iter(sample(self.row, windows, backend)[1])
        visits = tuple(_reading(words) for _ in range(self.m+1))
        state, _ = _read(words)
        if state != 1+visits[-1][2]:
            raise AssertionError("timed sample did not reach the subtraction")
        writes = []
        for cmd in cmds:
            w = _write(words, cmd, state, False)
            state, _ = _read(words)
            if state != cmd.dispatch[w.packet]:
                raise AssertionError("wrong arithmetic route")
            writes.append(w)
        hit = next(words) == detector(0)
        if hit != bool(writes[-1].raw & 1):
            raise AssertionError("wrong terminal detector")
        return visits, tuple(writes), hit

    def first_test(self, backend="auto"):
        """First match of a necessary 64-cell suffix through the detector date."""
        suffix = detector(0)[-64:]
        return first(self.row, suffix, self.date, backend,
                     site=-407+len(detector(0))-len(suffix))


def control(m, pair, p, b, backend="auto"):
    """At opening m, the joint subtract command receives p XOR b."""
    _natural(m)
    if b not in (0, 1):
        raise ValueError("expected a marker bit")
    header = _bits(_header(p), 13)
    lower = _lower(m, pair, int(p), backend)
    east, right = _east(m+1, m if b else None)
    displacement = 8*depth(STEP*m+PERIOD+pair.period)-STEP*m
    row = Row(lower+header+east, displacement-len(lower), right=right)
    return Gate(row, m, pair)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("p", type=int, choices=(0, 1))
    parser.add_argument("--switch", type=int, choices=(0, 1))
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--first", action="store_true")
    args = parser.parse_args()
    if args.switch is None:
        print(read(countdown(args.p, args.count), args.count))
        return
    g = control(args.count, Pair(args.x, args.y), args.p, args.switch)
    print("switch site", g.switch, "alarm date", g.date)
    print(g.observe())
    if args.first:
        print("first suffix", g.first_test())


if __name__ == "__main__":
    main()
