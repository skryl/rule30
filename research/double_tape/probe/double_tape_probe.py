#!/usr/bin/env python3
"""A recurring stationary branch on live Rule 30 cells."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.three.double_tape_three import EDGE, LATER, PERIOD, RAW
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo


CARD = _stock(-406, 385) + f"{456879:019b}"[::-1]


def detector(state):
    """A contiguous word at sites −406 through 7."""
    if state not in (1, 2):
        raise ValueError("expected state 1 or 2")
    return CARD + f"{RAW[state] & 1023:010b}"[::-1]


@lru_cache(maxsize=12)
def tape(turns, backend="auto"):
    """Supply one identical command per turn and one for the final detector."""
    _natural(turns)
    data = CARD
    for _ in range(turns):
        data = undo(PERIOD, data, EDGE, backend) + CARD
    return data


def install(turns, near=0, remote=0, *, backend="auto", left="0", right="0", extra=""):
    """Install the common tape. Independent inputs occupy sites 10 and 211."""
    if near not in (0, 1) or remote not in (0, 1):
        raise ValueError("expected two bits")
    lower = tape(turns, backend)
    high = RAW[1] + (int(near) << 12) + (int(remote) << 213)
    return Row(lower + f"{high:0214b}"[::-1] + extra, -2-len(lower), left, right)


class Trace(NamedTuple):
    states: tuple[int, ...]
    sensors: tuple[int, ...]
    samples: tuple[int, ...]
    alarms: tuple[tuple[int, int], ...]


def observe(row, turns, *, edits=()):
    """Replay one cone through all observations, including unscheduled ticks.

    Optional (turn, bit) interventions write only sites 10 through 22
    at state-1 visits. No intervention is made in the default replay.
    """
    _natural(turns)
    choices = dict(edits)
    for i, p in choices.items():
        _natural(i)
        if i >= turns or p not in (0, 1):
            raise ValueError("expected an existing turn and a bit")
    last = PERIOD*turns
    start = -406-last
    data = packed(cone(row, start, last+40))
    alarms = []
    states, sensors, samples = [], [], []
    words = [packed(detector(s)) for s in (1, 2)]
    mask = (1 << 414)-1
    for tick in range(last+19):
        cur = -start-tick
        i, phase = divmod(tick, PERIOD)
        if tick <= last:
            w = (data >> (cur-406)) & mask
            for s, v in enumerate(words, start=1):
                if w == v:
                    alarms.append((tick, s))
        if phase == 0:
            state = 1+((data >> (cur+7)) & 1)
            raw = (data >> (cur-2)) & ((1 << (2+10*state))-1)
            if raw != RAW[state] or (i and state != 1+samples[-1]):
                raise AssertionError(f"unexpected state or raw prefix at turn {i}")
            states.append(state)
            if i in choices:
                if state != 1:
                    raise ValueError("only state 1 accepts the patch")
                data &= ~(((1 << 13)-1) << (cur+10))
                data |= int(choices[i]) << (cur+10)
        if phase == 9*state:
            held = (data >> (cur+phase-2)) & ((1 << (2+2*state))-1)
            if held != LATER[state]:
                raise AssertionError(f"unexpected delayed prefix at turn {i}")
        if i < turns and phase == 9:
            sensors.append((data >> (cur+11)) & 7)
        if i < turns and phase == 11:
            b = (data >> (cur+11)) & 1
            h = sensors[-1]
            if b != int(state == 1 and (h & 1) and bool(h & 6)):
                raise AssertionError(f"wrong branch at turn {i}")
            samples.append(b)
        data ^= (data >> 1) | (data >> 2)
    if alarms != [(PERIOD*i, s) for i, s in enumerate(states)]:
        raise AssertionError("missing or spurious detector match")
    return Trace(tuple(states), tuple(sensors), tuple(samples), tuple(alarms))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("near", type=int, choices=(0, 1))
    parser.add_argument("remote", type=int, choices=(0, 1))
    parser.add_argument("--turns", type=int, default=12)
    opt = parser.parse_args()
    row = install(opt.turns, opt.near, opt.remote)
    out = observe(row, opt.turns)
    print("states", "".join(map(str, out.states)))
    print("samples", "".join(map(str, out.samples)))
    print("alarm ticks", [t for t, s in out.alarms if s == 2])


if __name__ == "__main__":
    main()
