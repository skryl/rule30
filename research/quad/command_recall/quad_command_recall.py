"""One ordinary bit returns to a later data input after a flag reset.

Both diagnostic replacements are optional. Each writes only one cell.
"""

from __future__ import annotations

import argparse

from research.quad.command.quad_command import PERIOD, gate, program, signature
from research.quad.station.quad_station import evolve

SCRIPT = ("imply", "set") + ("imply",) * 13
BASE = 96162753576803048
WATCH = signature("imply", 0)


def bit(row: int, j: int) -> int:
    return (row >> j) & 1


def fill(row: int, j: int, value: int) -> int:
    return row ^ ((bit(row, j) ^ value) << j)


def replay(data: int, send: int | None, record: int | None,
           show: bool = False) -> list[int]:
    field, width = program(SCRIPT, 16)
    row = field | ((BASE + data) << (width+6))
    issued = data if send is None else send
    saved = 1-issued if record is None else record
    reports = []
    for t in range(4081):
        if t == 8:
            assert bit(row, width) == data
            row = fill(row, width, issued)
            if show:
                print(f"tick    8  raw result {data}  issued {issued}")
        if t == 280:
            assert bit(row, width) == 1
        if t == 544:
            assert bit(row, width+536) == 1-issued
            row = fill(row, width+536, saved)
            if show:
                print(f"tick  544  site 537 before {1-issued}  after {saved}")
        if t % PERIOD == 0:
            n = t // PERIOD
            op = SCRIPT[n % len(SCRIPT)]
            p, q = 1-bit(row, width+5), bit(row, width+6)
            if n == 0:
                assert (p, q) == (1, data)
            if n == 1:
                assert p == issued
            if 2 <= n < 14:
                assert (p, q) == (1, 1)
            if n == 14:
                assert (p, q) == (1, saved)
            if n == 15:
                assert p == saved
                for v in (0, 1):
                    copied = fill(row, width+6, v)
                    assert bit(evolve(copied, 8), width-8) == gate("imply", saved, v)
            if show:
                print(f"tick {t:4}  {op:5}  prior {p}  data {q}")
        if t == 3816:
            assert bit(row, width) == saved
        if row >> (width-34) & ((1 << 40)-1) == WATCH:
            reports.append(t)
        row = evolve(row, 1)
        width -= 1
    assert reports == ([4080] if saved == 0 else [])
    if show:
        print("Reports through tick 4080", reports)
    return reports


def check() -> None:
    for d in (0, 1):
        replay(d, None, None)
        for s in (0, 1):
            replay(d, s, None)
            for b in (0, 1):
                replay(d, s, b)
    print("Verified both ordinary inputs and all independent issue and record choices.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=int, choices=(0, 1), default=1)
    parser.add_argument("--send", type=int, choices=(0, 1))
    parser.add_argument("--record", type=int, choices=(0, 1))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        replay(args.data, args.send, args.record, True)
