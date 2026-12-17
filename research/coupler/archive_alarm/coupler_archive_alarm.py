"""Compile a common stationary receiver for two generated KEEP records."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.march.spool.march_spool import ADAPT, RELEASE
from research.march.vault.march_vault import western
from research.moving_reel.march_triple.moving_reel_march_triple import install
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def span(age):
    return 130 + 52*age


def column_pair(history):
    """Reverse time is handled by packing early ticks in low positions."""
    return tuple(int("".join(s[i] for s in history)[::-1], 2) for i in (0, 1))


def back(a, b, end, ticks):
    """Solve for initial cells west of the known column pair.

    end gives the desired final row in west-to-east order, ending at
    the left column of the pair. The returned row ends one site west.
    """
    out = []
    for c in reversed(end):
        a, b = (a | b) ^ (a >> 1) ^ (int(c) << (ticks-1)), a
        out.append(str(a & 1))
    return "".join(reversed(out))


def source(data, age, extra, backend):
    """Collect true KEEP data, including a common pre-sample light cone."""
    row = install(*data, age+(extra+51)//52+1)
    site = -span(age)//2
    n = span(age)
    windows = [(u, site-1, 2) for u in range(n)]
    width = 50+39*(5+2*age)
    windows.append((n, site, width))
    windows += [(n+u, site-2, 2) for u in range(extra)]
    _, got = sample(row, windows, backend)
    return column_pair(got[:n]), got[n], got[n+1:]


class Reader(NamedTuple):
    rows: tuple[Row, Row]
    depth: int
    delay: int
    offset: int
    bits: tuple[int, int]
    ages: tuple[int, int]


def compile_pair(data, r, s, backend="auto"):
    if r < 0 or r >= s or (s-r) % 11:
        raise ValueError("ages must be increasing nonnegative and agree modulo eleven")
    extra = 128
    while True:
        p, q = (source(data, n, extra, backend) for n in (r, s))
        t = next((i for i, (a, b) in enumerate(zip(p[2], q[2])) if a[1] != b[1]), None)
        if t is not None:
            break
        extra *= 2
    depth = next(i for i, (a, b) in enumerate(zip(p[1], q[1])) if a != b)
    assert t > depth and p[2][:t] == q[2][:t]
    a, b = (span(n)+t+52 for n in (r, s))
    ear = -56+39*a-143*((39*a+33*b)//143+1)
    width = 39+32*b
    target = western([ADAPT[0], RELEASE], width-13)+"0"*12
    west = back(*column_pair(p[2][:t]), target, t) + p[2][0]
    assert len(west) == width+1
    result = []
    pins = 0xdfe92dd284a | (data[0] << 26) | (data[1] << 29) | (data[2] << 32)
    for age, record in ((r, p), (s, q)):
        n = span(age)
        before = back(*record[0], west[-width:], n) + str(record[0][0] & 1)
        field = install(*data, age)
        known = "".join(str(field[j]) for j in range(-n//2, 0))
        patch = before[-width:] + known + f"{pins:050b}"[::-1]
        start = -width-ear
        left = "".join(bit(234+start-j) for j in range(143))
        result.append(Row(patch, start, left, "0"))
    return Reader(tuple(result), depth, t, -ear, (int(p[2][t][1]), int(q[2][t][1])), (r, s))


def replay(reader, backend="auto", *, full=False, edit=False):
    """Replay the stored window, sample sequence and the two terminal words."""
    d = reader.offset
    reports = []
    observations = []
    for row, age, expected in zip(reader.rows, reader.ages, reader.bits):
        n = span(age)
        t = n+reader.delay
        windows = [(n, d-16, reader.depth+17)]
        windows += [(u, d-1, 1) for u in range(n, t+1)]
        windows += [(t, d-13, 13), (t+52, d-39, 13)]
        flip = (t, d-1) if edit else None
        used, seen = sample(row, windows, backend, flip=flip)
        assert int(seen[-3]) == expected
        assert int(seen[-2][::-1], 2) == expected << 12
        expected ^= int(edit)
        assert int(seen[-1][::-1], 2) == (0x17b2 if expected else 0x1c9a)
        observations.append(seen)
        if full:
            target = t+52+2*d-65
            _, at = first(row, "010", target+64, backend, vertical=True, flip=flip)
            assert at == (target if expected else None)
            reports.append(at)
    p, q = observations
    assert p[0][:-1] == q[0][:-1] and p[0][-1] != q[0][-1]
    assert p[1:-3] == q[1:-3]
    return used, reports


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("ages", nargs=2, type=int)
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--edit", action="store_true")
    args = cli.parse_args()
    reader = compile_pair((0, 1, 0), *args.ages)
    print("Matching cells", reader.depth, "sampling tick", reader.delay,
          "station", reader.offset-1, "answers", reader.bits, flush=True)
    print(replay(reader, full=args.full, edit=args.edit))
