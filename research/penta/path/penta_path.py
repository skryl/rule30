"""Audit the externally selected head samples on one fixed trajectory.

The native replay runs one period of the relevant moving rays, not the
superexponential scan time. Penta.Path.repeats and carrier justify reuse.
"""

import argparse
from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import tempfile

from research.compass_queue.overview.compass_queue import body
from research.penta.visits.penta_visits import compile_runner, encode, gather, replay, table


def site(t):
    if t < 0:
        raise ValueError("negative tick")
    return t - isqrt(max(0, t.bit_length()-1))


def logged(t):
    if t == 2:  # d=0 has one exposure, exactly at entry to level 1
        return True
    if t < 1:
        return False
    level = t-site(t)
    rem = t-1-(1 << (level**2))
    return rem >= 0 and rem.bit_count() <= 1 and rem.bit_length() <= level**2


@dataclass(frozen=True)
class Read:
    n: int
    elapsed: int
    extent: int
    bit: bool
    empty: bool


def dry(program, w, last):
    """The accelerated test of both flags, including after exhaustion."""
    elapsed, extent = body(w)+1, 3*len(w)
    for n in range(last+1):
        unit = 1 << (3*n)
        digit = elapsed//unit % 8
        if elapsed % unit or digit not in (1, 5, 7):
            raise AssertionError("invalid opening")
        high, empty = digit == 7, digit == 1
        yield Read(n, elapsed, extent, high, empty)
        if empty:
            elapsed += 7*unit
            extent += 3
        else:
            add = program.rules[n % len(program.rules)] if high else ""
            elapsed += (1 if high else 3)*unit + (body(add) << extent)
            extent += 3*len(add)


@dataclass(frozen=True)
class Image:
    command: int
    level: int
    shift: int
    head: int
    chosen: int
    period: int
    bit: bool
    empty: bool


def verify(samples, payload, digit, last):
    """Short header from native/penta_taps.cpp with all five one-hot inputs."""
    w = encode(str(digit))
    p = table(payload)
    width = 11
    shift = width+3*len(w)+3*max(map(len, p.rules))+10
    previous = 0
    for r, v in zip(dry(p, w, last), replay(samples, payload, digit, last), strict=True):
        raw = samples[digit, r.n]
        if (r.n, r.bit, r.empty) != (v.command, v.high, v.empty):
            raise AssertionError("erasing Rule 30 queries changed the answer")
        level = shift+raw.head_distance
        base = 1 << (level*level)
        q = 1 << (width+3*r.n+1)
        for b in range(2):
            t = base+1+b*q
            if not (logged(t) and site(t) == t-level and t > max(v.head_date, previous)):
                raise AssertionError("not a later exposure on the correct ray")
            k, remainder = divmod(t-1, q)
            if remainder or (raw.head >> (k % 4)) & 1 != b:
                raise AssertionError("raw carrier mismatch")
        chosen = base+1+q*r.bit
        if (chosen-v.head_date) % (2*q):
            raise AssertionError("selected the wrong return")
        previous = base+1+q
        yield Image(r.n, level, shift, v.head_date, chosen, 2*q, r.bit, r.empty)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--last", type=int, choices=range(7), default=5)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"penta_taps"
        compile_runner(path)
        backend, raw = gather(path, args.last, args.backend)
    print("native carrier check", backend)
    for payload in ("", "1", "3", "411"):
        for digit in range(5):
            frames = list(verify(raw, payload, digit, args.last))
            flags = "".join("-" if x.empty else str(int(x.bit)) for x in frames)
            print(f"{payload=!r} {digit=} {flags}  final scan time has {frames[-1].chosen.bit_length()} bits")


if __name__ == "__main__":
    main()
