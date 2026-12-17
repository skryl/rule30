"""Reproduce the finite crossing of BobbinStationResult.

The exponential gap between crossings is a Lean theorem. This program
executes only the finite edge and the entire home decision interval.
"""

from __future__ import annotations

from itertools import product

from research.bobbin.station.bobbin_station import BASE, PREFIX, WATCH, inverse, west
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool

OPS = PREFIX[:23] + ("erase",)
GATES = ((0, 1), (2, 2))
CUTOFF = 29403
MASK = (1 << 40) - 1


def check(p: int, q: int, *, storage: bool = False) -> tuple[int, ...]:
    """Return the four physical samples. Storage runs start from 11."""
    field, width = west(OPS)
    assert width == 6528
    a, b = (1, 1) if storage else (p, q)
    # Bit zero is site -6528. Everything farther west alternates.
    x = 1 | (field << 1) | ((BASE+a+2*b) << (width+7))
    # Rewind just the leading 96 sites to check the approach to the watch.
    y = x >> (width-33)
    for n in range(1, 57):
        y = inverse(y, 96, 0, 0)
        assert (y >> n) & MASK != WATCH

    out, reports = [], []
    for t in range(CUTOFF):
        if t in (8, 552, 5992):
            out.append(x >> (width+1) & 1)
        if t == 1088:
            assert (x >> (width+1081) & 1, x >> (width+537) & 1) == (a, b)
            assert not (x >> (width+6) & 1)
            if storage:
                x ^= ((a^p) << (width+1081)) | ((b^q) << (width+537))
        if t == 6256:
            out.append(x >> (width+6) & 1)
        if x >> (width-33) & MASK == WATCH:
            reports.append(t)
        x = (x << 1) ^ (x | (x >> 1))
    assert out == [a, b, 1-p*q, p*q]
    assert reports == ([6256] if p*q else [])
    # The stripe now covers every watch cell.
    assert x >> (width-33) & MASK == 0xAAAAAAAAAA
    return tuple(out)


def main() -> None:
    for p, q in product((0, 1), repeat=2):
        observed = check(p, q)
        changed = check(p, q, storage=True)
        pool = Pool()
        source = pool.execute(pool.compile((p, q), GATES), 4)
        assert tuple(r.phase for r in source.reports) == tuple(1+2*v for v in observed)
        assert (source.empty is not None) == bool(observed[-1])
        print(f"{p}{q}  ordinary {observed}  slots {changed}  FIFO exhausted {source.empty}")


if __name__ == "__main__":
    main()
