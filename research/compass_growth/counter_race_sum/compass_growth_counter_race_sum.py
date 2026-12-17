"""A repeated two-counter correction with an unbounded physical return.

The next contact is 14 times the next raw prefix plus 39 grid positions
after its predecessor. No digit test enters that schedule. The machine
uses its X remainder and the previous Y residue to choose adds or borrows.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_joint.compass_growth_counter_joint import FRONT, MACHINE as JOINT
from research.compass_growth.counter_race.compass_growth_counter_race import bit, upper
from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import meet
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import field, start
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import visit
from research.compass_growth.counter_race_interlock.compass_growth_counter_race_interlock import arm
from research.compass_growth.counter_race_store.compass_growth_counter_race_store import Reading, age, frames, history
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


def contacts(y):
    if y < 0:
        raise ValueError("negative register")
    n = 2+y
    yield n
    while y >= 13:
        y //= 13
        n += 14*y+39
        yield n


def family(x, k):
    if min(x, k) < 0:
        raise ValueError("negative prefix or repetition count")
    for _ in range(k):
        x = 4+13*(9+13*x)
    return 2+13*x


def encode(p, x, y, *, full=False):
    """Full installation or its exact cone through every possible report."""
    if min(p, x, y) < 0:
        raise ValueError("negative program parameter or register")
    timeline = [meet(p)]+[visit(p, n)+11 for n in contacts(y)]
    left = start(timeline[-1])
    if not full:
        left = max(left, -timeline[-1]-320)
    wall = "".join(str(bit(11+left-j)) for j in range(143))
    return Row(field(p, timeline, left)+upper(x+1), left, wall)


def adjustment(s, r):
    return (True, 13-s) if s+r >= 13 else (False, s)


@lru_cache(maxsize=32)
def source(p):
    """The source table has no tests other than ordinary DEC X and DEC Y."""
    if p < 0:
        raise ValueError("negative program parameter")
    table = {}
    for j in range(p+1):
        table["check", j] = ("decX", ("check", j+1) if j < p else ("stop",),
                              ("first",) if j == p else ("stop",))
    table["first",] = "decY", ("down", 1), ("bonus",)
    for s in range(13):
        table["down", s] = ("decY", ("carry",) if s == 12 else ("down", s+1),
                            ("stop",) if s in (1, 3, 7, 8, 11, 12) else ("boot", s))
        table["boot", s] = "decX", ("give", s, 0), ("bonus",)
        for r in range(13):
            borrow, n = adjustment(s, r)
            table["refill", s, r] = ("decX", ("give", s, r),
                                     ("tune", borrow, n) if n else ("first",))
            table["give", s, r] = "incY", ("refill", s, (r+1) % 13)
    table["carry",] = "incX", ("down", 0)
    for n in range(1, 14):
        for borrow in (True, False):
            nxt = ("tune", borrow, n-1) if n > 1 else ("first",)
            table["tune", borrow, n] = ("decY", nxt, ("stop",)) if borrow else ("incY", nxt)
    table["bonus",] = "incX", ("grow", 0)
    table["stop",] = ("halt",)
    for j, (op, *targets) in enumerate(JOINT[len(FRONT):]):
        table["grow", j] = op, *(("grow", t-len(FRONT)) for t in targets)
    refs = {key: j for j, key in enumerate(table)}
    machine = tuple((op, *(refs[q] for q in targets)) for op, *targets in table.values())
    return tuple(table), machine


def receive(p, suffix, archive=None):
    """Reconstruct both registers at one X visit.

    With no archive the current suffix is the only observation.
    For large runs a reversed raw site-six trace can replace the inverse.
    """
    if p < 0 or suffix <= 0:
        raise ValueError("invalid parameter or suffix")
    b = suffix.bit_length()+5
    t = b-(15+143*(p+1))
    bits = history(suffix) if archive is None else archive
    cutoff = t-visit(p, 0)-1
    credits = all(bits[d] for d in range(296, cutoff+1, 143))
    d = next((k for k in range(1, b+1) if 11*k-1 >= len(bits)
              or not bits[11*k-1]), b+1)
    i = max(0, d-14)//13
    s = max(0, 26+13*i-d) % 13

    def token(j):
        a = age(i, j)
        if a >= len(bits) or not bits[a]:
            return False
        origin = 443+286*i+143*j
        if t == meet(p)+origin:
            return not bits[origin]
        for v in range(13):
            rim = 11*(195*i+65+14*v-s)+2002*j-1
            if rim <= cutoff and not bits[rim]:
                return False
        return True

    debit = credits and token(0)
    return Reading(i, s, next((j for j in range(b) if not token(j)), b), credits, debit)


@dataclass(frozen=True)
class Event:
    tick: int
    pc: tuple
    pins: int
    next_pc: tuple
    delay: int
    read: Reading | None = None


@dataclass(frozen=True)
class Result:
    pc: tuple
    tick: int
    events: tuple
    first: int | None


def dispatch(p, pc, word, debit, gap):
    """Finite label and delay logic. There is one external X-test bit."""
    label, *args = pc
    zero, hot = word >> 1 & 1, word & 1
    if label == "check":
        i, = args
        x, bound = word >> 3 & 1, word >> 2 & 1
        if x != bound:
            return ("stop",), 1, 0
        return (("first",), 157, 0) if x else (("check", min(p, i+1)), 286, 0)
    if label == "first":
        return (("bonus",), 12, 0) if zero else (("down", 1), 11, 0)
    if label == "down":
        s, = args
        if zero:
            return (("stop",), 12, 0) if hot else (("boot", s), 11*(26-s), 0)
        return (("carry",), 1, 0) if s == 12 else (("down", s+1), 11, 0)
    if label == "carry":
        return ("down", 0), 10, 0
    if label in ("boot", "refill"):
        s = args[0]
        r = 0 if label == "boot" else args[1]
        if debit:
            return ("give", s, r), 1, 0
        if label == "boot":
            return ("bonus",), 1, 0
        borrow, n = adjustment(s, r)
        if not n:
            return ("first",), 143, 0
        return ("tune", borrow, n), 11, 11*((26 if borrow else 13)-n)
    if label == "give":
        s, r = args
        return ("refill", s, (r+1) % 13), 142, 0
    if label == "tune":
        borrow, n = args
        if borrow and zero:
            return ("stop",), 1, 0
        return (("first",), gap, 0) if n == 1 else (("tune", borrow, n-1), 11, gap)
    raise ValueError("unrecognized running label")


def decode(p, row, *, archive=False):
    """Drive the reader from the Rule 30 orbit. No input amounts or contacts."""
    if p < 0:
        raise ValueError("negative program parameter")
    stream, events = frames(row), []
    pc, due, gap = ("check", 0), 289, 0
    trace = bytearray()
    for t, frame in enumerate(stream):
        if frame & 15 == 12:
            raise AssertionError(("unexpected alarm", t))
        if archive:
            trace.append(frame >> 8 & 1)
        if t != due:
            continue
        if pc in (("bonus",), ("stop",)):
            first = None
            if pc == ("stop",):
                first = next((t+d for d in range(1, 34) if next(stream) & 15 == 12), None)
                if first is None:
                    raise AssertionError("missing stationary report")
            return Result(pc, t, tuple(events), first)
        word = (frame >> 6 & 7) | (frame >> 12 & 8)
        r = None
        if pc[0] in ("boot", "refill"):
            if word & 2:
                raise AssertionError(("unexpected X probe", t))
            r = receive(p, frame >> 8, trace[::-1] if archive else None)
        nxt, delay, gap = dispatch(p, pc, word, None if r is None else r.debit, gap)
        events.append(Event(t, pc, word, nxt, delay, r))
        pc, due = nxt, t+delay


def check(p, x, y, row, *, archive=False):
    """Run the source table only after the physical decoder has returned."""
    out = decode(p, row, archive=archive)
    pcs, machine = source(p)
    state = State(0, x, y)
    for e in out.events:
        if e.read is not None:
            if (e.read.balance, e.read.cursor) != (state.x, state.y):
                raise AssertionError(("registers", e, state))
            if not e.read.credits or e.read.digit != e.pc[1]:
                raise AssertionError(("stored writes", e))
        nxt = state.step(machine)
        if (pcs[state.pc], pcs[nxt.pc]) != (e.pc, e.next_pc):
            raise AssertionError(("source instruction", e, state, nxt))
        state = nxt
    if out.pc != pcs[state.pc]:
        raise AssertionError(("end label", out.pc, pcs[state.pc]))
    return out


def replay(p, x, y, *, archive=False, full=False):
    return check(p, x, y, encode(p, x, y, full=full), archive=archive)


def borrow_alarm(p, row, item):
    """Diagnostic eleven-site alternative at an actual subtract instruction."""
    if item.pc[:2] != ("tune", True):
        raise ValueError("expected a borrowing instruction")
    altered = arm(row, p, item.tick)
    out = decode(p, altered)
    if out.first != item.tick+3 or out.events[-1].pc != item.pc:
        raise AssertionError(("unexpected borrow diagnostic", out.first, item))
    return out


def deleted(p, row, item):
    """Test one credit deletion at its original tick and one current bit edit."""
    if item.read is None or not item.read.debit:
        raise ValueError("expected a positive debit")
    d = age(item.read.cursor, 0)
    t = item.tick
    width = 15+143*(p+1)+t-5
    _, (regular,) = sample(row, [(t, 6, width)])
    _, (changed,) = sample(row, [(t, 6, width)], flip=(t-d, 6))
    raw = int(regular[::-1], 2)
    late = int(changed[::-1], 2)
    if (raw ^ late).bit_length() != d+1:
        raise AssertionError("wrong propagated discrepancy")
    choices = []
    for suffix in (late, raw ^ (1 << d)):
        read = receive(p, suffix)
        if read.debit:
            raise AssertionError("accepted an erased credit")
        choices.append(dispatch(p, item.pc, item.pins, read.debit, 0)[0])
    return tuple(choices)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p", "x", "y"):
        parser.add_argument(name, type=int)
    parser.add_argument("--archive", action="store_true", help="cache the raw site-six history")
    parser.add_argument("--full", action="store_true", help="materialize the full exterior bound")
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    result = replay(args.p, args.x, args.y, archive=args.archive, full=args.full)
    for event in result.events:
        if args.trace or event.next_pc[0] == "boot" or (
                event.pc[0] in ("boot", "refill") and not event.read.debit):
            print(event.tick, event.pc, "to", event.next_pc, event.read or "")
    print("parked", result.pc, "at", result.tick, "visits", len(result.events),
          "first 0011", result.first)
