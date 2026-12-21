"""Two stationary sites on the same weighted row.

The first phase is sent to the all-time detector. Later a separate
valuation-dependent failure switches a read at the east edge of the
initial patch. All read times are externally observed. Only the three
sensitivity checks edit generated bits.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_majority_shift as shift
from research.general.lamp_stop import borrow_dock as dock
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Read:
    delay: int
    operand: int
    result: int


@dataclass(frozen=True)
class Dual:
    engine: str
    alarm: int
    station: int
    tick: int
    trigger: tuple[int, int]
    extra: tuple[int, int]
    data: int
    ordinary: Read
    changed: Read
    repaired: Read
    both: Read


def replay(weights, value, *, backend="auto"):
    w = tuple(weights)
    r = 96*(1+sum(w))
    b = shift.install(w, r, (), True)
    x = b.row(value)
    n = sum(a*((value >> k) & 1) for k, a in enumerate(w))
    if not n:
        raise ValueError("the dual trial requires a positive count")
    j = shift.index((n & -n).bit_length()-1)
    s = b.start+96*n
    t = s+j//2+2
    u = 2238+534*len(w)+1216*sum(w)+j
    pos = b.origin-b.start+u-j-1
    if pos < max(b.pins) or "1" in x.data[pos+1-x.start:]:
        raise AssertionError("wrong eastern station")
    event = t, pos+t-u
    extra = s, pos+s-u-3
    alarm = dock.date(b.deadline)
    windows = [(s, extra[1], 1), (t, event[1], 1), (u+1, pos-2, 4),
               (u+2, pos, 1), (u+3, pos, 1)]

    def trial(changes, scan=False):
        probe = windows + ([(alarm, dock.SITE, len(dock.MARKER))] if scan else [])
        engine, (m, bit, cells, fast, slow, *last) = sample(x, probe, backend, flips=changes)
        if scan and last != [dock.MARKER]:
            raise AssertionError("missing detector word")
        if int(bit) != (1 if j % 2 else (j//2) % 2):
            raise AssertionError("missing terminal trigger")
        far, near, current, sel = map(int, cells)
        arg = far ^ (1-near) if sel else near
        result = int((fast, slow)[sel])
        if result != current ^ arg:
            raise AssertionError("bad stationary update")
        return engine, int(m), Read(sel+1, arg, result)

    engine, data, a = trial([], True)
    _, _, c = trial([extra])
    _, _, d = trial([event])
    _, _, e = trial([extra, event])
    if a.delay+d.delay != 3 or a.delay != c.delay or d.delay != e.delay:
        raise AssertionError("selector should reverse only on repair")
    for p, q in ((a, c), (d, e)):
        if (p.result != q.result) != (p.delay == 2) or (p.operand != q.operand) != (p.delay == 2):
            raise AssertionError("wrong operand")
    return Dual(engine, alarm, pos, u+1, event, extra, data, a, c, d, e)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("value", type=int)
    ap.add_argument("--weights", type=int, nargs="+", default=[1])
    ap.add_argument("--backend", default="auto")
    print(replay(**vars(ap.parse_args())))


if __name__ == "__main__":
    main()
