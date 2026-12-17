"""Radix-13 machine with one physical contact per numeral prefix.

The fixed comparator and the Y drain retain their local ports. At each X
refill read only the current finite suffix from site 6. No X-empty pulse
is installed. Rays of earlier INC X writes supply the credits.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import bit, upper
from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import meet
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import Interval, field, labels, machine, start, times
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, visit
from research.compass_growth.counter_race_reader.compass_growth_counter_race_reader import Event, dispatch
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


def plan(y):
    """One contact for each Y drain, including the final empty drain."""
    if y < 0:
        raise ValueError("negative register")
    m = 2
    while y:
        yield Interval(m, y, 1)
        y //= 13
        m += 26*y+39
    yield Interval(m, 0, 1)


def encode(p, x, y):
    if min(p, x, y) < 0:
        raise ValueError("negative parameter or register")
    timeline = times(p, plan(y))
    left = start(timeline[-1])
    wall = "".join(str(bit(11+left-j)) for j in range(143))
    return Row(field(p, timeline, left)+upper(x+1), left, wall)


def frames(row, flip=None):
    """Exact row stream cropped from site -2 through the last one."""
    left = row.start
    if left > -2 or row.right != "0" or len(row.left) != 143:
        raise ValueError("expected fixed wall on the left and blank on the right")
    if any(int(v) != bit(11+left-i) for i, v in enumerate(row.left)):
        raise ValueError("incorrect exterior phase")
    row_bits = int(row.data[::-1], 2)
    t = 0
    while True:
        if t == flip:
            row_bits ^= 1 << (6-left)
        yield row_bits >> (-2-left)
        edge = 12+39*t+left
        wider = (row_bits << 2) | bit(edge-2) | (bit(edge-1) << 1)
        row_bits = wider ^ ((wider >> 1) | (wider >> 2))
        left -= 1
        t += 1


def history(suffix):
    """All invertible site-six ages from the present finite suffix.

    Moving column j starts at present site 6+j. At age j it reaches site
    6. The blank exterior supplies the two initial high columns.
    """
    if suffix <= 0:
        raise ValueError("a nonempty current suffix is required")
    width = suffix.bit_length()
    inverse = Inverse(width, 0, 0)
    out = bytearray(width)
    for j in range(width-1, 0, -1):
        inverse.column(suffix >> j & 1)
        out[j] = inverse.a >> (width-j) & 1
    out[0] = suffix & 1
    return out


def age(i, j):
    return 296+286*i+143*j


@dataclass(frozen=True)
class Reading:
    cursor: int
    digit: int
    balance: int
    credits: bool
    debit: bool


def inspect(p, suffix):
    """Decode using just the fixed parameter and current row from site 6."""
    if p < 0:
        raise ValueError("negative program parameter")
    bits = history(suffix)
    b = len(bits)+5
    t = b-(15+143*(p+1))
    cutoff = t-visit(p, 0)-1
    credits = all(bits[d] for d in range(296, cutoff+1, 143))
    dist = next((d for d in range(1, b+1) if 11*d-1 >= len(bits)
                 or not bits[11*d-1]), b+1)
    i = max(0, dist-14)//13
    r = max(0, 26+13*i-dist) % 13

    def token(j):
        d = age(i, j)
        if d >= len(bits) or not bits[d]:
            return False
        origin = 443+286*i+143*j
        if t == meet(p)+origin:
            return not bits[origin]
        for v in range(13):
            rim = 11*(195*i+65+13*r-v)+2002*j-1
            if rim <= cutoff and not bits[rim]:
                return False
        return True

    debit = credits and token(0)
    amount = next((j for j in range(b) if not token(j)), b)
    return Reading(i, r, amount, credits, debit)


@dataclass(frozen=True)
class Refill:
    tick: int
    suffix: int
    pins: int
    read: Reading


@dataclass(frozen=True)
class Decision:
    pc: int
    tick: int
    events: tuple
    refills: tuple
    first: int | None


def decode(p, row):
    """No input values, pass schedule or precomputed clock trace."""
    if p < 0:
        raise ValueError("negative program parameter")
    first, _, _, reload_x, up_y, bonus, stop, _ = labels(p)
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
        events.append(Event(t, pc, word, nxt, delay))
        pc, due = nxt, t+delay


def replay(p, x, y):
    """Run the reader first. Cross-check all instructions independently."""
    seen = decode(p, encode(p, x, y))
    table = machine(p)
    state = State(0, x, y)
    refills = iter(seen.refills)
    for event in seen.events:
        if event.pc == labels(p)[3]:
            read = next(refills).read
            if (read.balance, read.cursor) != (state.x, state.y) or not read.credits:
                raise AssertionError(("registers", event.tick, read, state))
        nxt = state.step(table)
        if (state.pc, nxt.pc) != (event.pc, event.next_pc):
            raise AssertionError(("instruction", event, state, nxt))
        state = nxt
    if state.pc != seen.pc:
        raise AssertionError(("terminal", state, seen))
    return seen


@dataclass(frozen=True)
class Intervention:
    tick: int
    written: int
    ray: int
    at_write: Reading
    at_ray: Reading
    alarm: int | None


def intervene(p, row, ref, j=0):
    """Two counterfactuals at one fixed, previously observed refill."""
    if not 0 <= j < ref.read.balance:
        raise ValueError("expected an outstanding credit")
    d = age(ref.read.cursor, j)
    write = ref.tick-d
    ray = inspect(p, ref.suffix ^ (1 << d))
    alarm = None
    for t, frame in enumerate(frames(row, write)):
        if alarm is None and frame & 15 == 12:
            alarm = t
        if t == ref.tick:
            changed = frame >> 8
            break
    if (changed ^ ref.suffix).bit_length() != d+1:
        raise AssertionError("wrong rightmost discrepancy")
    earlier = inspect(p, changed)
    if earlier.debit or ray.debit or not ref.read.debit:
        raise AssertionError("credit deletion did not reverse the decision")
    return Intervention(ref.tick, write, 6+d, earlier, ray, alarm)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p", "x", "y"):
        parser.add_argument(name, type=int)
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--erase", type=int, nargs=2, metavar=("REFILL", "DEPTH"))
    args = parser.parse_args()
    result = replay(args.p, args.x, args.y)
    if args.trace:
        for e in result.events:
            print(e.tick, "pc", e.pc, "next", e.next_pc, "delay", e.delay)
    for k, item in enumerate(result.refills):
        print("refill", k, "at", item.tick, "pins", f"{item.pins:04b}"[::-1], item.read)
    print("parked", result.pc, "at", result.tick, "visits", len(result.events),
          "first 0011", result.first)
    if args.erase:
        k, j = args.erase
        seed = encode(args.p, args.x, args.y)
        print(intervene(args.p, seed, result.refills[k], j))
