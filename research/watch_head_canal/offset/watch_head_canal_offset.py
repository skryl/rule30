"""Exact Offset source and date arithmetic plus a short physical replay.

The astronomical loaded Queue and the universal coupling are proved in
Lean. The reduced replay uses an 11-tick shift, the real comparator
and the same two stationary observables.
"""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.watch_head_canal.cable.watch_head_canal_cable import tick
from research.watch_head_canal.duplex.watch_head_canal_duplex import Bits, Pairs, RHYTHM, assemble, pin, release
from research.watch_head_canal.octet.watch_head_canal_octet import APPEND
from research.watch_head_canal.square.watch_head_canal_square import controls, entry, raw

PERIOD = 1 << 28
GAP = (1 << 13) + (1 << 28)


def put(n: int, xs: Bits, w: Bits) -> Bits:
    """Set both neutral bits in each right-arm U frame."""
    m = 2*(n+1)**3
    if n < 0 or len(w) != 14*(23*(n+1)**3+2) or len(xs) != m or set(xs)-{0, 1}:
        raise ValueError("Inconsistent length, scale or flags.")
    y = list(w)
    start = len(w)-14*(m+1)
    for i, flag in enumerate(xs):
        y[start+14*i+4] = y[start+14*i+9] = flag
    return tuple(y)


def first_mark(w: Bits) -> tuple[int, Bits]:
    """Compute the reference command and payload by actual source steps."""
    q = deque(w)
    for k in range(16*len(w)):
        if not q:
            break
        if k % 14 == 3 and q[0]:
            return k, tuple(q)
        if q.popleft():
            q.extend(APPEND.get(k % 14, ()))
    raise ValueError("No marked reference command in range.")


@dataclass(frozen=True, repr=False)
class Plan:
    command: int
    contact: int
    stamp: int
    point: int
    spacing: int


@lru_cache(maxsize=2)
def plan(n: int) -> Plan:
    """Calculate the actual large integers for the length-only reference."""
    w = raw(n)
    length = len(w)
    command, tape = first_mark(w)
    t = PERIOD*((entry(tape) << (3*command))-entry(w))
    k = length + 7*length*(length.bit_length()+1) + 3
    count = (PERIOD << (24*k+3*length)) + n + 2
    slots = t+count
    T = 9*slots+1
    before = 14*(21*(n+1)**3+1)
    return Plan(command, t, release(T), pin(T)+7*slots+1+t, PERIOD*GAP << (3*before))


def advance(n: int, xs: Bits) -> int:
    """Ordinary ticks in the forward part of the installation."""
    if len(xs) != 2*(n+1)**3 or set(xs)-{0, 1}:
        raise ValueError("Inconsistent flag word.")
    return plan(n).spacing * sum(b << (42*i) for i, b in enumerate(xs))


def decode(n: int, stamp: int) -> Bits:
    """Decode a valid first missing high at site 2."""
    ref = plan(n)
    u = (ref.stamp-stamp)//ref.spacing
    return tuple((u >> (42*i)) & 1 for i in range(2*(n+1)**3))


def check(n: int, xs: Bits) -> tuple[int, int]:
    """Independent raw and reference calculations of both dates."""
    ref = plan(n)
    w = raw(n)
    y = put(n, xs, w)
    i, payload = first_mark(y)
    assert i == ref.command
    shift = advance(n, xs)
    assert shift == PERIOD*(entry(y)-entry(w)) and shift % 11 == 0
    contact = PERIOD*((entry(payload) << (3*i))-entry(y))
    assert contact == ref.contact-shift > 0
    stamp = ref.stamp-shift
    assert decode(n, stamp) == xs
    return contact, stamp


def reduced(pairs: Pairs, shift: int) -> tuple[int | None, int | None]:
    """Full every-tick finite run with an always-high short upper ray."""
    t = 12
    if shift not in (0, 11):
        raise ValueError("Use 0 or 11 ticks for the reduced replay.")
    slots = t+len(pairs)
    T = 9*slots+1
    point = pin(T)+7*slots+1+t
    due = release(T)
    end = due+24
    base = -end-3
    x = assemble(t, 1, pairs, base)
    for _ in range(shift):
        x = tick(x)
    loss = alarm = None
    value = 1
    for k in range(end+1-shift):
        j, phase = divmod(k+shift-t, 9)
        if 0 <= j <= len(pairs) and not phase:
            assert (x >> (point-7*j-base)) & 1 == value
            if j < len(pairs):
                a, b = pairs[j]
                value &= int(a == b)
        if loss is None and x >> (2-base) & 1 != RHYTHM >> (k % 11) & 1:
            loss = k
        if alarm is None and x >> (-2-base) & 15 == 12:
            alarm = k
        x = tick(x)
    assert loss == (due-shift if value else None)
    assert alarm == (due-shift+1 if value else None)
    return loss, alarm


if __name__ == "__main__":
    for n in range(3):
        flags = tuple(i % 2 for i in range(2*(n+1)**3))
        contact, stamp = check(n, flags)
        print(n, "reference command", plan(n).command, "flag bits", len(flags),
              "date bit lengths", contact.bit_length(), stamp.bit_length())
    for fault in (None, 0):
        tests = controls(1, raw(1, fault), 1)
        print("Reduced, fault", fault, [reduced(tests, v) for v in (0, 11)])
