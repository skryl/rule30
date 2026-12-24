"""Read four simultaneous cells at each tap and verify repeated local updates."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank import TAPS
from research.coupler.stripe_select.coupler_stripe_select_bank_response import fires, inputs
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Cell:
    raw: int
    old: int
    enabled: int
    toggle: int

    @property
    def code(self):
        return ("." if not self.enabled else "H" if not self.toggle else "T")


def cell(bits, tick):
    """Read A, U, C, D on rays j, j+2, j+3, j+4 of a single frame."""
    a, u, c, d = map(int, bits[2]+bits[4:7])
    raw = c | (u & d)
    enabled = u ^ raw
    return Cell(raw, raw ^ (tick % 2), enabled, enabled & (a ^ raw))


def check(frames, start, period):
    cells = tuple(cell(row, start+k) for k, row in enumerate(frames))
    last = None
    for k in range(1, len(frames)-3):
        v, n = cells[k:k+2]
        a, u = int(frames[k][2]), int(frames[k][4])
        majority = int(a+u+v.raw >= 2)
        if (1-n.raw, n.old) != (majority, v.old ^ v.toggle):
            raise AssertionError(("stored update", start+k))
        if v.enabled != fires(frames, k):
            raise AssertionError(("wrong enable", start+k))
        pulse = v.toggle if v.enabled else 1-n.enabled
        if pulse != int(frames[k-1][0]):
            raise AssertionError(("action decoder", start+k))
        if last is not None:
            if k-last > period or v.old != int(frames[last+2][6]) ^ ((start+last) % 2):
                raise AssertionError(("previous output", start+k))
        if v.enabled:
            if v.raw != 1-u or n.old != a ^ ((start+k) % 2):
                raise AssertionError(("issued value", start+k))
            if last is not None and k-last < 2:
                raise AssertionError("overlapping markers")
            last = k
        if k >= period+1:
            prev = cells[k-period]
            if prev.code != v.code or prev.old == v.old:
                raise AssertionError(("wrong recurrence", start+k))
            if not any(c.toggle for c in cells[k-period:k]):
                raise AssertionError(("no toggle", start+k))
    return cells


def table(columns, start, i):
    """Check the simultaneous lower-latch truth tables, with both target bits."""
    groups = {}
    words = tuple(product((0, 1), repeat=i))
    p = 4 << i
    for k in range(2*p, len(columns[0])-3):
        w = tuple(a[k].old for a in columns[:i])
        r = columns[i][k]
        key = (start+k) % 4, w, r.old
        if groups.setdefault(key, r.code) != r.code:
            raise AssertionError(("unstable instruction", key))
    if len(groups) != 8*len(words):
        raise AssertionError("missing assignment")
    out = []
    for phase in range(4):
        left, right = ("".join(groups[phase, w, b] for w in words) for b in (0, 1))
        if left != right:
            raise AssertionError("target changes instruction")
        out.append(left)
    if sum(line.count("T") for line in out) % 2 != 1:
        raise AssertionError("even toggle parity")
    return tuple(out)


def replay(compiled=False, deep=False, backend="auto"):
    rows, _ = inputs(compiled)
    taps = TAPS if deep else TAPS[:2]
    start = 500000 if deep else 8192 if compiled else 1024
    windows = [(t, j-t-2, 8) for t in range(start, start+164) for j in taps]
    runs, tables = [], []
    for row in rows:
        engine, data = sample(row, windows, backend)
        columns = [check(data[i::len(taps)], start, 4 << i) for i in range(len(taps))]
        tables.append(tuple(table(columns, start, i) for i in range(len(taps))))
        runs.append(columns)
    dates = []
    for i in range(1, len(taps)):
        x, y = (r[i] for r in runs)
        k = next(k for k in range(1, (4 << i)+1) if x[k].code != y[k].code)
        dates.append((taps[i], start+k, x[k].code, y[k].code))
    return engine, tuple(tables), tuple(dates)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compiled", action="store_true")
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, tables, dates = replay(args.compiled, args.deep, args.backend)
    print(engine, dates)
    for pin, rows in enumerate(tables):
        for j, phases in zip(TAPS, rows):
            print(pin, j, *phases)


if __name__ == "__main__":
    main()
