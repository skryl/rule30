"""Adjacent valid counter inputs diverge at an arbitrarily late carry.

The same initial layout encodes 13q+12 and 13q+13 except within eleven
negative sites. Decode only from the evolving row and the fixed table.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import upper
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import labels, machine
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, visit
from research.compass_growth.counter_race_reader.compass_growth_counter_race_reader import Event, dispatch
from research.compass_growth.counter_race_store.compass_growth_counter_race_store import (
    Decision, Refill, encode as ordinary, frames, history, inspect,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


def arm(row, p, tick):
    """Realize a change at site -9 fourteen ticks before the chosen visit.

    The two boundary columns come from the equality layout. Its lower
    field is the same for all X. Only the eleven required sites of the
    inverse image are placed on the initial row.
    """
    u = tick-14
    lo = -19-u-row.start
    if u <= 0 or lo < 0 or lo+11 > -row.start:
        raise ValueError("command falls outside the lower installation")
    ref = Row(row.data[:-row.start]+upper(p+1), row.start, row.left)
    queries = [(t, -8-u+t, 2) for t in range(u)]+[(u, -19, 11)]
    _, words = sample(ref, queries)
    pair = (sum(int(w[j]) << t for t, w in enumerate(words[:-1])) for j in (0, 1))
    inv = Inverse(u, *pair)
    columns = (inv.column(int(c) ^ (i == 0)) for i, c in enumerate(words[-1][::-1]))
    patch = "".join(map(str, columns))[::-1]
    return Row(row.data[:lo]+patch+row.data[lo+11:], row.start, row.left)


def encode(p, x, y):
    if min(p, x, y) < 0:
        raise ValueError("negative parameter or register")
    if (y+1) % 13:
        return ordinary(p, x, y)
    return arm(ordinary(p, x, y+1), p, visit(p, 2+y))


def decode(p, row):
    """The ordinary reader with one additional raw bit for the stop delay."""
    if p < 0:
        raise ValueError("negative program parameter")
    first, down, up_x, reload_x, up_y, bonus, stop, _ = labels(p)
    pc, due = 0, 289
    events, refills = [], []
    stream = frames(row)
    for t, frame in enumerate(stream):
        if frame & 15 == 12:
            raise AssertionError(("unexpected early alarm", t))
        if t != due:
            continue
        if pc in (bonus, stop):
            lit = None
            if pc == stop:
                lit = next((t+d for d in range(1, 34) if next(stream) & 15 == 12), None)
                if lit is None:
                    raise AssertionError("no report in the certified delay")
            return Decision(pc, t, tuple(events), tuple(refills), lit)
        word = (frame >> 6 & 7) | (frame >> 12 & 8)
        if pc == reload_x:
            pins, suffix = frame >> 6 & 15, frame >> 8
            if pins != 8:
                raise AssertionError(("unexpected X probe", t, pins))
            r = inspect(p, suffix)
            refills.append(Refill(t, suffix, pins, r))
            nxt, delay = (up_y, 1) if r.debit else (first, 143)
        else:
            nxt, delay = dispatch(p, pc, word)
            if down <= pc < up_x and nxt == stop and frame >> 5 & 1:
                delay = 1
        events.append(Event(t, pc, word, nxt, delay))
        pc, due = nxt, t+delay


def check(p, x, y, row):
    """Independently compare every emitted instruction to the source table."""
    seen = decode(p, row)
    table = machine(p)
    state = State(0, x, y)
    refills = iter(seen.refills)
    for event in seen.events:
        if event.pc == labels(p)[3]:
            r = next(refills).read
            if (r.balance, r.cursor) != (state.x, state.y) or not r.credits:
                raise AssertionError(("registers", event.tick, r, state))
        nxt = state.step(table)
        if (state.pc, nxt.pc) != (event.pc, event.next_pc):
            raise AssertionError(("instruction", event, state, nxt))
        state = nxt
    if state.pc != seen.pc:
        raise AssertionError(("terminal", state, seen))
    return seen


@dataclass(frozen=True)
class Echo:
    tick: int
    ray: int
    balance: int
    after_stop: bool
    continuing: bool


@dataclass(frozen=True)
class Pair:
    tick: int
    changes: tuple
    earlier: Decision
    later: Decision
    echoes: tuple


def pair(p, q):
    """Check both real inputs. Additional post-halt measurements are diagnostics."""
    if min(p, q) < 0:
        raise ValueError("negative parameter or pair index")
    y = 13*q+12
    tick = visit(p, 2+y)
    b = ordinary(p, p, y+1)
    a = arm(b, p, tick)
    changed = tuple(a.start+i for i, (x, y0) in enumerate(zip(a.data, b.data)) if x != y0)
    if min(changed) < -5-tick or max(changed) != 5-tick:
        raise AssertionError("wrong patch interval")
    earlier, later = check(p, p, y, a), check(p, p, y+1, b)
    if earlier.first != tick+3 or earlier.events[:-1] != later.events[:len(earlier.events)-1]:
        raise AssertionError("different earlier controls or wrong first hit")
    last, carry = earlier.events[-1], later.events[len(earlier.events)-1]
    if (last.tick, carry.tick, last.word & 3, carry.word & 3) != (tick, tick, 3, 0):
        raise AssertionError("missing opposed raw branches")
    stream = frames(a)
    echoes = []
    measures = {r.tick: r for r in later.refills[:q+1]}
    for t, frame in enumerate(stream):
        if t not in measures:
            continue
        ref = measures.pop(t)
        d = t-(tick+1)
        suffix = frame >> 8
        if (ref.suffix ^ suffix).bit_length() != d+1:
            raise AssertionError(("rightmost discrepancy", t))
        if history(suffix)[d] or not history(ref.suffix)[d]:
            raise AssertionError(("carry write", t))
        other = inspect(p, suffix)
        if other.debit or not ref.read.debit:
            raise AssertionError(("debit", t))
        echoes.append(Echo(t, 6+d, ref.read.balance, other.debit, ref.read.debit))
        if not measures:
            break
    return Pair(tick, changed, earlier, later, tuple(echoes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("q", type=int)
    args = parser.parse_args()
    result = pair(args.p, args.q)
    print("inputs Y", 13*args.q+12, 13*args.q+13)
    print("changed sites", result.changes, "branch tick", result.tick)
    print("first 0011", result.earlier.first, result.later.first)
    for event in result.echoes:
        print(event)
