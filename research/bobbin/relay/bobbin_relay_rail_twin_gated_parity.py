"""Forward replay of the 51-ray parity receiver and its checkerboard switch."""

from itertools import product
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated as gated
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WIDTH = 51
RAW = 0x558D0FAF203D5
PHASE = (0x556ECBF5171DF, 0x20882BF5171DF)


def initial(bit, program):
    """A header, the unmodified literal records and one fixed receiver."""
    prefix = gated.initial(bit, program)
    return Row(f"{RAW:051b}" + prefix.data, prefix.start - WIDTH, "01")


def paired(m, h, p, b):
    if not 0 <= h < 2*m + 2 or p not in (0, 1) or b not in (0, 1):
        raise ValueError("bad paired input")
    bits = [1]*(2*m + 2) + [b, 1-b]
    bits[h] = p
    return tuple(f"0{v}" for v in bits)


class Reading(NamedTuple):
    pulses: int
    marker: int
    inputs: str
    adder: str
    reuse: str
    date: int
    site: int
    junction: str
    fork: str
    repaired: str


def _probe(cut, j):
    t = 4 + 15*j
    return t, t - cut + 1, 1


def _strip(cut, j):
    t = 4 + 15*j
    return t, t - cut - 50, WIDTH


def _windows(cut, j):
    t = 4 + 15*j
    date = 37 + 30*(j//2)
    site = date - cut - 43
    return ((t + 5, t + 5 - cut + 2, 1),
            (t + 26, t + 26 - cut - 36, 8),
            (t + 28, t + 28 - cut - 36, 4),
            (t + 29, t + 29 - cut - 36, 2),
            (date, site - 33, 36),
            (date + 1, site - 33, 35),
            (date + 2, site - 33, 34))


def observe(bit, program, *, backend="auto"):
    """One ordinary forward run. All samples are fixed by the record count.

    The moving pin is read at every pulse, even before the first record
    can finish. The candidate dates and sites cover every legal count.
    """
    k = len(program)
    cut = 22 + gated.WIDTH*k
    tests = [(*gated.alarm(j), 1) for j in range(k)]
    pins = [_probe(cut, j) for j in range(92*k+1)]
    strips = [_strip(cut, j) for j in range(92*k+1)]
    choices = [_windows(cut, j) for j in range(91*k, 92*k+1)]
    queries = sorted(set(tests + pins + strips + [q for group in choices for q in group]))
    engine, data = sample(initial(bit, program), queries, backend)
    cells = dict(zip(queries, data))
    if any(cells[q] == "0" for q in tests):
        raise ValueError("underflow before terminal")
    pulses = next(j for j, q in enumerate(pins) if cells[q] == "0")
    if pulses < 91*k:
        raise AssertionError("early release")
    for j, q in enumerate(strips[:pulses+1]):
        if int(cells[q], 2) != PHASE[j % 2]:
            raise AssertionError(f"receiver phase mismatch at pulse {j}")
    group = choices[pulses - 91*k]
    marker, inputs, adder, reuse, junction, fork, repaired = [cells[q] for q in group]
    for window in (junction, fork, repaired):
        if window[:32] != "01"*16:
            raise AssertionError("incorrect checkerboard phase")
    date, first, _ = group[4]
    return engine, Reading(pulses, int(marker), inputs, adder, reuse, date,
                           first + 33, junction[-4:], fork[-3:], repaired[-2:])


def expected(k, count, marker):
    """Specification only. The compiler and replay do not use these values."""
    r = 91*k + count
    p, b = r % 2, marker
    c = 1 - (p | b)
    x = p ^ b
    date = 37 + 30*(r//2)
    site = date - (22 + 1958*k) - 43
    return Reading(r, b, f"{1-p}00{p}{1-b}{1-b}{b}{b}",
                   f"{1-c}{c}{x}{x}", f"{1-x}{1-(p & b)}",
                   date, site, f"00{c}0", f"1{c}{c}", f"0{1-c}")


def main():
    total = set()
    for m in range(4):
        for h in (0, 2*m + 1):
            for p, b in product(range(2), repeat=2):
                program = paired(m, h, p, b)
                engine, r = observe(0, program)
                if r != expected(len(program), 2*m+2+p, b):
                    raise AssertionError((program, r))
                if (r.date, r.site) != (5527 + 2760*m, -2370 - 1156*m):
                    raise AssertionError((program, r))
                total.add((m, h, p, b))
                if m == 0 and h == 0:
                    print(f"{p=} {b=} {r}")
    print(f"{engine}, {len(total)} physical programs, last switch at {r.date}, {r.site}")


if __name__ == "__main__":
    main()
