#!/usr/bin/env python3
"""Repeated stationary tests on a raw Rule 30 signal, with a remote selector."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

PERIOD = 143
BASE = 0x85ade5a420fa313a3bdf23c1cdcca43cbe7


def port(d):
    _natural(d)
    return 14+13*d


def tap(d):
    return port(d)+7


def due(d, k):
    _natural(d, k)
    return 11*(k+1)+26*(d+1)


def background(d, start, width):
    """Increasing physical site order at a sample time."""
    phase = 26+start-port(d)
    return "".join(str((BASE >> ((phase+i) % PERIOD)) & 1) for i in range(width))


def _attach(upper, d, start, data):
    """Keep the entire upper row from the end of a finite patch."""
    high = start+len(data)
    end = max(high, upper.start+len(upper.data))
    left = background(d, start-PERIOD, PERIOD)[::-1]
    return Row(data+cone(upper, high, end), start=start, left=left,
               right=cone(upper, end, end+len(upper.right)))


def contact(upper, d):
    """All sites at and above port(d)+10 are arbitrary."""
    return _attach(upper, d, port(d)+10, "")


def install(upper, d, m, a, b, c):
    """Place the physical three-cell selector 143m sites higher."""
    _natural(d, m, a, b, c)
    if max(a, b, c) > 1:
        raise ValueError("expected three input bits")
    j = port(d+11*m)
    code = 4+8*a+16*b+32*c
    return _attach(upper, d, j+2, f"{code:017b}"[::-1])


@dataclass(frozen=True)
class Trace:
    # Each sample runs from J through J+9. Index 7 is the monitored tap.
    samples: tuple[str, ...]
    hits: tuple[int, ...]

    @property
    def raised(self):
        return next((k for k, row in enumerate(self.samples) if row[7] == "1"), None)

    @property
    def first(self):
        return self.hits[0] if self.hits else None


def watch(x, d, through, *, flip=None, backend="python"):
    """All detector ticks and all checkpoints on the same exact light cone."""
    _natural(through)
    windows = []
    for t in range(through+1):
        windows.append((t, -2, 4))
        if t % 11 == 0:
            windows.append((t, port(d), 10))
    _, raw = sample(x, windows, backend, flip=flip)
    hits, frames = [], []
    entries = iter(raw)
    for t in range(through+1):
        if next(entries) == "0011":
            hits.append(t)
        if t % 11 == 0:
            frames.append(next(entries))
    return Trace(tuple(frames), tuple(hits))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, help="number of 143-site relay intervals")
    parser.add_argument("inputs", help="three bits ABC, select A when B is one and C otherwise")
    parser.add_argument("--d", type=int, default=0)
    parser.add_argument("--flip", action="store_true", help="toggle only the selector cell")
    parser.add_argument("--extra", type=int, default=202)
    args = parser.parse_args()
    if len(args.inputs) != 3 or set(args.inputs)-set("01"):
        parser.error("supply three bits")
    a, b, c = map(int, args.inputs)
    d, m = args.d, args.m
    _natural(args.extra)
    x = install(Row("", right="01101"), d, m, a, b, c)
    edit = (0, port(d+11*m)+6) if args.flip else None
    horizon = due(d, 26*m)+args.extra
    result = watch(x, d, horizon, flip=edit)
    selected = a if b ^ args.flip else c
    assert result.first == (due(d, 26*m) if selected else None)
    if m:
        assert result.raised == (26*m if selected else None)
    print(f"selected={selected} port={port(d)} copies={result.samples[26*m+1][:3]} "
          f"first_hit={result.first} through={horizon}")
