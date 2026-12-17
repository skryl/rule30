"""Natural delayed DECJZ results at a stationary Rule 30 detector.

A translation fixed by the initial total and loop length suffices
for every input split that reaches the selected test. Compare
README.md for the exact scope.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_delay.compass_growth_counter_delay import group
from research.compass_growth.counter_guard.compass_growth_counter_guard import raw
from research.compass_growth.counter_stored.compass_growth_counter_stored import Deferred, State, encode, parse, run, size, tag, tick
from research.compass_growth.counter_table.compass_growth_counter_table import Header
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import advance, distances, snapshot


def pack(table, c, n, transfer, echo):
    return str(int(bool(transfer)))+str(int(bool(echo)))+group(n)+encode(table, c)


def unpack(word):
    if len(binary(word)) < 2:
        raise ValueError("missing mode bits")
    j, n = 2, 0
    while j < len(word) and word[j] == "1":
        if j+1 == len(word):
            raise ValueError("truncated prefix length")
        n |= int(word[j+1]) << ((j-2)//2)
        j += 2
    if j >= len(word) or word[2:j+1] != group(n):
        raise ValueError("invalid prefix length")
    table, c = parse(word[j+1:])
    return table, c, n, word[0] == "1", word[1] == "1"


@dataclass(frozen=True)
class Schedule:
    index: int
    depth: int
    direct: int
    echo: int

    @property
    def guard(self):
        d = self.depth
        x = advance(1, (d+1)//2, (2 << d)-1)
        return f"{x:0{d+1}b}"


def schedule(table, label, total, n, transfer):
    """No split of the initial mass or future labels enter this calculation."""
    if n <= 0 or total < n:
        raise ValueError("need a positive prefix within the total")
    value = tag(table, label)
    capacity = size(len(table)-1)
    initial = max(capacity, 2*total+4)
    target = initial+2*(2*n if transfer else n)
    pivots = distances(target+1)
    d0, d = pivots[initial], pivots[target]
    anchor = Header(0, value, total, d0, 2 << initial).start+(d0-1)//2
    m = total if transfer else total-n
    prior = target-max(capacity, 2*m+4)
    base = Header(prior, value, m, d-prior, 2 << target).start
    correction = (d+1)//2+n-anchor
    return Schedule(target, d, base+correction, 4*(2 << target)**4+correction)


def prepare(word):
    table, c, n, transfer, echo = unpack(word)
    op, *args = table[c.pc]
    total = c.x+c.y
    if not op.startswith("dec") or (c.y if op.endswith("Y") else c.x) < n:
        raise ValueError("the selected register must reach the requested DECJZ")
    if transfer:
        if table[args[0]] != ("inc"+("X" if op.endswith("Y") else "Y"), c.pc):
            raise ValueError("need the corresponding transfer loop")
    elif args[0] != c.pc:
        raise ValueError("need DECJZ looping on nonzero")
    if len(table) % 2 == 0 and 2*total+4 > size(len(table)-1):
        raise ValueError("append an unreachable HALT for stable address parity")
    timing = schedule(table, c.pc, total, n, transfer)
    time = timing.echo if echo else timing.direct
    return timing, time-timing.depth


@lru_cache(maxsize=8)
def visits(record, count):
    return tuple(run(record, count))


@dataclass(frozen=True)
class Replay:
    timing: Schedule
    shift: int
    observed: int
    path: tuple
    alternate: State
    next_tick: int
    before: str
    after: str
    trace: tuple

    @property
    def decision(self):
        return self.path[-1].read.gate

    @property
    def gate_site(self):
        return self.timing.direct-self.observed


def replay(word):
    timing, shift = prepare(word)
    table, c, n, transfer, echo = unpack(word)
    path = visits(encode(table, c), (2*n if transfer else n)+1)
    last = path[-1]
    gate = last.read.gate
    d, j = timing.depth, timing.index
    observed = shift+d
    if last.tick != timing.direct or gate.port != -d:
        raise AssertionError("the predicted date or ray missed the actual DECJZ")
    if not last.tick < timing.echo < last.tick+1+last.remaining:
        raise AssertionError("copy outside the handoff")
    if echo != (observed == timing.echo):
        raise AssertionError("wrong observation mode")
    start = path[0].probe.width//2-1
    before = f"{snapshot(start+observed-1, j+1):0{d+1}b}"
    after = f"{snapshot(start+observed, j+1):0{d+1}b}"
    # At the preceding tick the active ray is site -1 and the upper
    # edge is site d-1. A literal physical tick tests the center.
    _, (post,) = sample(Row(before, -1), [(1, 0, d+1)], "python")
    if post != after or int(post[0]) != gate.bit:
        raise AssertionError("stationary measurement disagrees with the gate")
    if after != f"{snapshot(start+last.tick, j+1):0{d+1}b}":
        raise AssertionError("post-write copy differs")
    # The right edge reaches the observation region for the first time
    # at shift. All earlier detector words are entirely blank.
    bits = snapshot(start+shift, j+1)
    trace = raw(int(f"{bits:0{d+1}b}"[::-1], 2), d)
    if trace[-1] != after or any(r == timing.guard for r in trace[:-1]):
        raise AssertionError("unexpected early guard hit or lost arrival")
    if (trace[-1] == timing.guard) != bool(gate.bit):
        raise AssertionError("wrong guarded zero test")
    delay, alt = tick(0, last.probe.flip(gate.port))
    if not isinstance(delay, Deferred) or alt.gate.bit == gate.bit:
        raise AssertionError("alternate branch was not recognized")
    return Replay(timing, shift, observed, path, alt.gate.target,
                  last.tick+1+last.remaining, before, after, trace)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of units before the chosen test")
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--drain", action="store_true", help="drain X, then HALT on zero")
    parser.add_argument("--echo", action="store_true", help="read the delayed copy")
    args = parser.parse_args()
    table = (("decX", 0, 1), ("halt",)) if args.drain else (("decX", 1, 0), ("incY", 0))
    record = pack(table, State(0, args.x, args.y), args.n, not args.drain, args.echo)
    result = replay(record)
    print("shift", result.shift, "guard", result.timing.guard)
    for v in result.path:
        print("tick", v.tick, v.read.gate.state, "bit", v.read.gate.bit)
    print("gate site", result.gate_site, "detector tick", result.observed)
    print("stationary update", result.before[:3], "to", result.after[0])
    print("guard hit", result.trace[-1] == result.timing.guard)
    print("next", result.decision.target, "forced alternative", result.alternate)
    print("next ordinary instruction", result.next_tick)
