#!/usr/bin/env python3
"""Physical joint subtraction triggered by a live stationary branch."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _back
from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe.double_tape_probe import CARD
from research.double_tape.three.double_tape_three import CODE, EDGE, LEAD, PERIOD, RAW
from research.double_tape.three_cycle.double_tape_three_cycle import Debit, Write, _mode, _read, _windows, _write, tape
from research.double_tape.three_signal.double_tape_three_signal import Patch, marker
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


def register(value, last, k=None):
    """A zero leading digit. Packet label 4 holds and label 3 debits."""
    _natural(value)
    if k is None:
        k = max(0, (value.bit_length()-1)//2)
    return Debit(k, value, 0, mask=16, dispatch=(1, 0 if last else 2, 1, 1, 1))


@dataclass(frozen=True)
class Pair:
    x: int
    y: int
    kx: int | None = None
    ky: int | None = None

    @property
    def commands(self):
        return register(self.x, False, self.kx), register(self.y, True, self.ky)

    @property
    def period(self):
        return sum(c.period for c in self.commands)

    @property
    def minimum(self):
        return (self.period+1616+1211)//1212


@dataclass(frozen=True)
class Turn:
    tick: int
    readings: tuple[int, ...]
    x: Write
    y: Write

    @property
    def alarm(self):
        return bool(self.y.raw & 1)


@dataclass(frozen=True)
class Machine:
    patch: Patch
    series: tuple[Pair, ...]
    index: int

    def observe(self, backend="auto"):
        """Read both trit interfaces, each physical digit and the five-state routes."""
        turns, windows, start = [], [], 0
        for i, pair in enumerate(self.series):
            if i:
                start += PERIOD*(3*self.patch.m+1)
            probes = tuple(start+PERIOD*j for j in range(1 if i else self.index+1))
            for t in probes:
                windows.extend(_mode(t))
                windows.extend(((t+9, 11, 3), (t+11, 11, 1)))
            entry = probes[-1]+PERIOD
            tail = [(entry+t, j, w) for t, j, w in _windows(pair.commands, None)[0]]
            windows.extend(tail)
            turns.append((probes, tail))
            start = self.patch.ticks[i]
        windows = sorted(set(windows))
        data = dict(zip(windows, sample(self.patch.row, windows, backend)[1]))
        out, reset = [], 0
        for pair, (probes, tail), tick in zip(self.series, turns, self.patch.ticks):
            readings = []
            for t in probes:
                state, code = _read(iter(data[w] for w in _mode(t)))
                if state != 1+reset or code >> 7 != 456879:
                    raise AssertionError("wrong probe state or command")
                h = packed(data[t+9, 11, 3])
                bit = int(data[t+11, 11, 1])
                if bit != int(not reset and h & 1 and bool(h & 6)):
                    raise AssertionError("incorrect live sample")
                readings.append(bit)
                reset = bit
            words = iter(data[w] for w in tail)
            state, _ = _read(words)
            if state != 1+reset:
                raise AssertionError("sample did not reach the arithmetic input")
            writes = []
            for cmd in pair.commands:
                result = _write(words, cmd, state, False)
                state, _ = _read(words)
                if state != cmd.dispatch[result.packet]:
                    raise AssertionError("wrong arithmetic return")
                writes.append(result)
            a, b = writes
            if a.trigger != reset or b.trigger != a.raw & 1:
                raise AssertionError("broken physical borrow path")
            reset = b.raw & 1
            out.append(Turn(tick, tuple(readings), a, b))
        return tuple(out)


@lru_cache(maxsize=8)
def _lower(series, index, m, backend):
    guard = marker(m)
    data = tape(guard, backend)
    for i in reversed(range(len(series))):
        a, b = series[i].commands
        data = a.load(b.load(data, backend), backend)
        for _ in range(1 if i else index+1):
            data = _back(data, PERIOD, EDGE, backend)+CARD
        if i:
            for k in reversed(guard):
                data = _back(data, PERIOD, EDGE, backend)+LEAD+f"{CODE[k]:026b}"[::-1]
    return data


def install(series, near=1, remote=1, *, index=3, m=None, backend="auto"):
    """The number of initial probe turns is index+1. Three selects AND."""
    series = tuple(series)
    if not series or not all(isinstance(r, Pair) for r in series):
        raise ValueError("expected a nonempty sequence of pairs")
    if near not in (0, 1) or remote not in (0, 1) or index not in range(4):
        raise ValueError("expected two bits and an index in 0 through 3")
    minimum = max(p.minimum for p in series)
    if m is None:
        m = minimum
    _natural(m)
    if m < minimum:
        raise ValueError("guard too short for these operands")
    ticks = [PERIOD*(index+1)+series[0].period]
    for pair in series[1:]:
        ticks.append(ticks[-1]+PERIOD*(3*m+2)+pair.period)
    data = _lower(series, index, m, backend)
    if len(data) != ticks[-1]+PERIOD*(3*m+1):
        raise AssertionError("incorrect tape length")
    high = RAW[1]+(int(near) << 12)+(int(remote) << 213)
    row = Row(data+f"{high:0214b}"[::-1], -2-len(data))
    return Machine(Patch(row, tuple(ticks), m), series, index)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("near", type=int, choices=(0, 1))
    parser.add_argument("remote", type=int, choices=(0, 1))
    parser.add_argument("registers", type=int, nargs="+", help="alternating X and Y values")
    parser.add_argument("--index", type=int, choices=range(4), default=3)
    args = parser.parse_args()
    if len(args.registers) % 2:
        parser.error("supply an even number of register values")
    series = [Pair(x, y) for x, y in zip(args.registers[::2], args.registers[1::2])]
    machine = install(series, args.near, args.remote, index=args.index)
    for turn in machine.observe():
        print(turn)
    print("alarm ticks", machine.patch.hits())


if __name__ == "__main__":
    main()
