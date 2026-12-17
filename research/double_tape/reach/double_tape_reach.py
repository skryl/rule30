#!/usr/bin/env python3
"""Test synchronized writes on the two one-cell-separated inputs."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.double_tape.branch.double_tape_branch import STEP, machine, rays
from research.double_tape.cycles.double_tape_cycles import Strip
from research.general.packets.relay import evolve


@dataclass(frozen=True)
class Observation:
    tick: int
    zero: int
    positive: int


def checkpoints(site, count):
    """Both zero outcomes, at the same four-block clock and the same site."""
    _natural(count)
    if site >= 180:
        raise ValueError("expected a site below 180")
    strips = [Strip(machine(b, target=0), site, 200, 0) for b in (1, 3)]
    states = [s.advance(s.start, 8) for s in strips]
    samples = []
    for n in range(count):
        if n:
            states = [s.advance(x, 8*64) for s, x in zip(strips, states)]
        words = [evolve(x | s.upper, 24) for s, x in zip(strips, states)]
        assert [x >> (182-site) & 1 for x in words] == [1, 0]
        assert [x >> (180-site) & 1 for x in words] == [0, 0]
        samples.append(Observation(STEP*(1+64*n)+24, words[0] & 1, words[1] & 1))
    return samples


def separation(count=3):
    """Recheck both seventh carry positions and the synchronized result."""
    positions = [rays(machine(b, target=0), 7) for b in (1, 3)]
    assert [r[-1] for r in positions] == [170, 177]
    samples = checkpoints(177, count)
    for n, row in enumerate(samples):
        assert row.zero == 1 and row.positive == 1-n % 2
    return positions, samples


def reach(k, start=0):
    """Find an equal target followed by differing writes at digit k.

    The positive observation may use the same epoch or one later.
    """
    _natural(k, start)
    if k < 7:
        raise ValueError("the two-phase guarantee starts at index 7")
    site = rays(machine(3, target=0), k+1)[k]
    end = start+(1 << (k-5))
    samples = checkpoints(site, end+2)
    for shift in (0, 1):
        for n in range(start, end):
            if (samples[n].zero == samples[n+shift].positive and
                    samples[n+1].zero != samples[n+shift+1].positive):
                return site, n, shift, samples[n].zero, samples[n+1].zero
    raise AssertionError("the verified window did not contain a write")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digit", type=int)
    parser.add_argument("--count", type=int, default=3)
    args = parser.parse_args()
    if args.digit is None:
        positions, rows = separation(args.count)
        print(positions)
        for row in rows:
            print(row)
    else:
        print(reach(args.digit))
