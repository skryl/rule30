"""Equality by ordinary Bobbin exhaustion and a generated phase-three head.

The source runs below are exact. The optional Rule 30 replay substitutes
shorter preparation and flight delays in the verified receiver circuit.
"""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.copper.twice.copper_twice import age
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, X, Y
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load, scan, send
from research.queue_veto.bobbin.queue_veto_bobbin import RATE
from research.queue_veto.compare.queue_veto_compare import short_check
from research.general.rule30.rule30 import binary


K2, K3 = "323333", "332333"


def primary(a, b):
    return ("3"*24 if a else K3*4)+(K3*5 if b else "3"*30)+("3"*6 if a else K3)


def balance(a, b):
    return (K3+(K3 if a else "3"*6)+(K2*5 if b else "3"*30)
            +(K3*4 if a else "3"*24)+K3*4)


def seed(u, v):
    """Independent literal choices alone determine each timer digit."""
    u, v = binary(u), binary(v)
    if len(u) != len(v):
        raise ValueError("expected two words of equal length")
    pairs = list(zip(map(int, u), map(int, v)))
    early = "".join((primary(a, not b)+primary(not a, b))*4 for a, b in pairs)
    late = "".join((balance(a, b)+balance(not a, not b))*9 for a, b in pairs)
    return early+K3*(80*len(u))+balance(True, True)+late


def records(u, v):
    return "".join("010000" if t == "3" else "100000" for t in seed(u, v))+"0000"


class Decision(NamedTuple):
    head: int
    empty: int | None
    period: int
    launch: int


def check(u, v, *, all_commands=False):
    """Verify full generation boundaries, then inspect the actual selected command."""
    labels = records(u, v)
    initial = load(labels)
    n = len(u)
    mismatches = sum(a != b for a, b in zip(u, v))
    if len(labels) != 15480*n+544 or len(initial) != 77400*n+2721:
        raise AssertionError("initial width")
    state = scan(0, initial)
    clock = 0
    boundaries = {}
    queue = initial
    for generation in range(9):
        if generation == 2 and state != State(0, tuple(map(int, seed(u, v)))):
            raise AssertionError("wrong initial timer FIFO")
        if generation == 4:
            if clock != 184380*n+6495:
                raise AssertionError("fourth generation date")
            selected = queue
        if generation >= 5 and len(state.ones) != 20*mismatches:
            raise AssertionError("survivor count")
        if generation == 6 and queue != X*(20*mismatches):
            raise AssertionError("first periodic tape")
        if generation == 7 and queue != Y*(20*mismatches):
            raise AssertionError("opposite tape")
        if generation == 8 and queue != X*(20*mismatches):
            raise AssertionError("failed return")
        boundaries[clock] = queue
        clock += len(queue)
        queue = "".join(TABLE[r] for r in state.ones)
        state = send(*state)
        if state != scan(clock, queue):
            raise AssertionError("position projection")
    cut = 120*n+3
    tape = selected[cut:]+"".join(TABLE[i % 5] for i, x in enumerate(selected[:cut]) if x == "1")
    if len(tape) != 360*n+32 or (tape[0] == "1") != (u == v):
        raise AssertionError("selected head or width")
    command = 184500*n+6498
    next_tape = tape[1:]+("0" if tape[0] == "1" else "")
    boundaries[command] = tape
    boundaries[command+1] = next_tape
    end = 184905*n+6535
    if all_commands:
        raw = deque(initial)
        writes = 0
        for i in range(clock+1):
            if i in boundaries and "".join(raw) != boundaries[i]:
                raise AssertionError(("ordinary command mismatch", i))
            if not raw:
                if i != end or u != v:
                    raise AssertionError(("unexpected empty queue", i))
                break
            if raw.popleft() == "1":
                raw.extend(TABLE[i % 5])
                if i < len(initial):
                    writes += 1
        if writes != len(labels):
            raise AssertionError("earlier productive commands")
    launch = RATE*age(command, tape)
    following = RATE*age(command+1, next_tape)
    unit = RATE << command
    for k in (0, 1, 541199):
        release = unit*(1+4*((1 << len(tape))+1+k))
        if launch >= release-(33*n+10):
            raise AssertionError("launch after selector start")
        if (release-launch) % (4*unit) != 2*unit*int(u != v):
            raise AssertionError("incorrect half-period phase")
        if u == v and release+4*unit+74 >= following:
            raise AssertionError("late response")
    return Decision(command, end if u == v else None, 200*mismatches, launch)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("u")
    parser.add_argument("v")
    args = parser.parse_args()
    result = check(args.u, args.v, all_commands=True)
    print("head command", result.head)
    print("empty command", result.empty)
    print("eventual period", result.period)
    print("launch bit length", result.launch.bit_length())
    print("short physical route", *short_check(args.u, args.v))
