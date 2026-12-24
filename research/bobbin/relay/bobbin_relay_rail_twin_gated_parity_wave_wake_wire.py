"""Track a generated bit east to a later physical write, then vary one initial cell."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_write as write
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


def alternative(row, site):
    """One difference at tick zero, retaining both absolute exterior phases."""
    width = len(row.left)
    begin = row.start-width*max(0, (row.start-site+width-1)//width)
    if site >= row.start+len(row.data):
        raise ValueError("expected a western site")
    data = cone(row, begin, row.start+len(row.data))
    i = site-begin
    return Row(data[:i]+str(1-int(data[i]))+data[i+1:], begin, row.left, row.right)


def contrast(rows, taps, bit, old=0):
    """Pick two visits differing in just this coordinate of the lower word."""
    phase, table, _ = write.controlled(rows, taps)
    n = len(taps)-1
    visits = {}
    for s in range(phase, phase+8*(1 << n), 4):
        if int(rows[s][taps[-1]]) == old:
            word = sum(int(rows[s][d]) << k for k, d in enumerate(taps[:-1]))
            visits[word] = s
    for i, c in enumerate(table):
        j = i ^ (1 << bit)
        if table[j] != c:
            return visits[i], visits[j]
    raise AssertionError("missing input dependence")


class Flight(NamedTuple):
    departure: int
    arrival: int
    flip_site: int
    source: int
    correction: int
    control: int
    old: int
    result: int


def trace(row, o, t, i, d, *, backend="auto"):
    if d <= i+2 or (d-i) % 2:
        raise ValueError("incompatible lanes")
    delay = (d-i-2)//2
    s = t-delay
    start = o-s+i
    change = start-s
    if s < 0 or change > -908:
        raise ValueError("too early")
    path = [(s+v, start+v, 3) for v in range(delay+1)]
    out = (t+1, o-t-1+d, 1)
    engine, values = sample(row, path+[out], backend=backend)
    source = int(values[0][0])
    live, correction = source, 0
    for a, b, c in values[:-2]:
        if int(a) != live:
            raise AssertionError("broken propagation")
        correction ^= int(b) | int(c)
        live = source ^ correction
    control, guard, old = map(int, values[-2])
    result = int(values[-1])
    if guard or control != live or result != control ^ old:
        raise AssertionError("incorrect arrival")

    changed = alternative(row, change)
    _, (before, after, answer) = sample(changed, [path[0], path[-1], out], backend=backend)
    if (int(before[0]) == source or before[1:] != values[0][1:] or
            int(after[0]) == control or after[1:] != values[-2][1:] or
            int(answer) == result):
        raise AssertionError("single initial change failed to reverse the write")
    return engine, Flight(s, t, change, source, correction, control, old, result)


def verify(*, deep=False, bit=0, old=0, backend="auto"):
    wave = write.wake.wave
    base, index, program = write.wake.EXAMPLES[0]
    x = wave.launch(base, index, 0, program, backend=backend)
    start = wave.date(base)
    o = 2*start-908
    levels, span, ticks = (3, 214256, 524288) if deep else (2, 144, 1280)
    t = start+ticks
    windows = [(s, o-s, span+1) for s in range(t, t+3*write.wake.clock(levels-1)+1)]
    used, rows = sample(x, windows, backend=backend)
    taps = write.audit(rows, levels)
    a, b = contrast(rows, taps, bit, old)
    i, d = taps[bit], taps[-1]
    first, second = (trace(x, o, t+r, i, d, backend=backend)[1] for r in (a, b))
    if (first.source == second.source or first.correction != second.correction or
            first.control == second.control or first.result == second.result or
            first.old != old or second.old != old):
        raise AssertionError("contrasting pair failed")
    return used, (i, d), first, second


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--deep", action="store_true", help="track transfers to the third tap")
    args = parser.parse_args()
    for bit in range(1+args.deep):
        for old in range(2):
            print(*verify(deep=args.deep, bit=bit, old=old), flush=True)


if __name__ == "__main__":
    main()
