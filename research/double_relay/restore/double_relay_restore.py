"""Two live debits with restoration on X, then a signed operation on Y."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.signed.double_relay_signed import (
    CLOCK, FINAL, MOVES, Bank, Station, _Run, _clear, _compile, _width, branch, digits,
)
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


BORROW = 216
BRIDGE = (5, 8, 182)


def words(a, k):
    return tuple((11, 18, 72079+((a >> i & 1) << 17)) for i in range(k))


class Readings(NamedTuple):
    opening: int
    first: int
    restored: int
    second: int
    closing: int
    zero: int


class Trace(NamedTuple):
    x: Readings
    test: int
    y: Bank
    hits: tuple
    date: int


def _check(a, k, edit):
    if edit is None:
        return
    if not isinstance(edit, (tuple, list)) or len(edit) != 2:
        raise ValueError("expected a digit and a phase")
    i, phase = edit
    if not isinstance(i, int) or i not in range(k) or phase not in (2, 3):
        raise ValueError("expected a digit of X and phase 2 or 3")
    if phase == 3 and a % (1 << i):
        raise ValueError("restoration edit needs a live borrow")


def location(site, i, phase):
    return 11*i+phase, site-7*i+phase-1


def _read(run, k, edit):
    """Sample before an optional edit, as in orbits.sample."""
    values = [0]*5
    q = 1
    for i in range(k):
        if run.raw >> run.j & 1023 != BORROW*q:
            raise AssertionError(("incorrect packet", i))
        if run.j < 18 or run.raw >> (run.j-18) & 131071 != 72079:
            raise AssertionError(("incorrect digit", i))
        d = run.raw >> (run.j-1) & 1
        value = d
        for j, phase in enumerate((0, 2, 3, 4, 5)):
            if j:
                run.evolve(2 if j == 1 else 1)
            cell = run.raw >> (run.j-1) & 1
            if cell != value ^ (q if phase in (2, 4) else 0):
                raise AssertionError(("bad write", i, phase))
            values[j] |= cell << i
            if edit is not None and (i, phase) == tuple(edit):
                run.raw ^= 1 << (run.j-1)
                value ^= 1
        q &= 1-value
        run.evolve(6)
        run.j -= 18
    if run.raw >> run.j & 1023 != BORROW*q:
        raise AssertionError("incorrect output packet")
    zero = run.raw >> (run.j+3) & 1
    if values[3]+1 != values[4]+(zero << k):
        raise AssertionError("invalid balance")
    return Readings(*values, zero)


def bank(a, k, *, edit=None, upper=0, backend="auto"):
    k = _width(a, k, 0)
    _check(a, k, edit)
    if not isinstance(upper, int) or upper < 0:
        raise ValueError("expected packed upper cells")
    data = _compile(words(a, k), "", backend)
    j = len(data)
    raw = int(data[::-1] or "0", 2) | ((BORROW+(upper << 10)) << j)
    return _read(_Run(raw, j, -j), k, edit)


@lru_cache(maxsize=24)
def _install(a, k, b, l, zero, nonzero, backend):
    lead = words(a, k)+(BRIDGE, branch(zero, nonzero))+digits(b, l)+((2, 3, 6),)
    ticks = 11*k+5*l+14
    chunks = (ticks+12)//13
    lead += ((1, 2, 0),)*(13*chunks-ticks)
    span = chunks+len(FINAL)
    d = 8*((7*span+47)//48)
    while True:
        n = span+d
        commands = lead+tuple((13, 19, op) for op in FINAL+(CLOCK,)*d)
        stripe = ("1" if n % 2 else "")+"01"*(53*n//2)
        tape = _compile(commands, stripe, backend)
        if _clear(tape, span, n):
            break
        if d == 2048*span:
            raise AssertionError("uniform guard failed")
        d = min(2048*span, 2*d)
    site = len(tape)-66*n
    if site != 6*n+7*chunks-4*k-5:
        raise AssertionError("wrong board alignment")
    row = Row(tape+f"{BORROW:010b}"[::-1], -66*n, "10")
    return Station(row, site, (11*k, site-7*k+3), 13*n+4)


def install(a, b, *, k=None, l=None, zero="up", nonzero="down", backend="auto"):
    return _install(a, _width(a, k, 0), b, _width(b, l, 1), zero, nonzero, backend)


def replay(a, b, *, k=None, l=None, zero="up", nonzero="down", edit=None,
           flip=False, backend="auto"):
    """Observe an ordinary trajectory, a stored digit edit or a test cell edit."""
    k, l = _width(a, k, 0), _width(b, l, 1)
    _check(a, k, edit)
    row, site, decision, date = _install(a, k, b, l, zero, nonzero, backend)
    end = date+23
    lo = -64-end
    raw = int(cone(row, lo, end+73)[::-1], 2)
    run = _Run(raw, site-lo, lo, True)
    x = _read(run, k, edit)
    if decision != (run.t, run.j+lo+run.t+3):
        raise AssertionError("wrong decision location")
    if flip:
        run.raw ^= 1 << (run.j+3)
    test = run.raw >> (run.j+3) & 1
    run.evolve(5)
    run.j -= 8
    if run.move() != -test:
        raise AssertionError("bad bridge")
    run.evolve(7)
    run.j -= 12
    y = run.bank(l)
    if x.opening != a or y.opening != b or y.mode != (zero if test else nonzero):
        raise AssertionError("invalid operand or selected operation")
    run.evolve(2)
    run.j -= 3
    if run.raw >> run.j & 1 != (y.carry == "down"):
        raise AssertionError("incorrect alarm request")
    run.evolve(end-run.t+1)
    return Trace(x, test, y, tuple(run.hits), date)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--k", type=int)
    parser.add_argument("--l", type=int)
    parser.add_argument("--zero", choices=MOVES, default="up")
    parser.add_argument("--nonzero", choices=MOVES, default="down")
    parser.add_argument("--edit", type=int, nargs=2, metavar=("DIGIT", "PHASE"))
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        r = replay(**vars(args))
        print("X", r.x, "answer", r.test)
        print("Y", r.y)
        print("Detector date", r.date, "hits", r.hits)
    except ValueError as exc:
        parser.error(str(exc))
