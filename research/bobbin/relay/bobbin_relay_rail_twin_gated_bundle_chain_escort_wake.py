"""Decode a fixed adjacent pair at consecutive Escort clock lows.

Only the two temporal columns enter the reverse passes. The independent
spatial reference and actual detector bits are collected separately.
The positions of the windows come from the companion Escort experiment.
"""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory, TemporaryFile

from research import REPO_ROOT
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import (
    periodic, plan, trial,
)
from research.general.orbits.orbits import EXE, cone


def dimensions(g, d):
    if not 0 < d <= g or g < 2:
        raise ValueError("unsupported width or divisor")
    w = 181116*g*d
    t = 15*(8229*g-1)*d
    return w, t, w-t


def unpack(a, b):
    """Decode the starting row from east to west, using only observed ticks."""
    if not a or len(a) != len(b) or set(a+b) - set("01"):
        raise ValueError("expected two equally long nonempty bit strings")
    x, y = int(a[::-1], 2), int(b[::-1], 2)
    prefix = []
    for _ in range(len(a)):
        prefix.append(str(x & 1))
        x, y = (x >> 1) ^ (x | y), x
    return "".join(prefix)


def margin(row, period):
    """Last disagreement with the periodic continuation in a reversed row."""
    if not 0 < period < len(row):
        raise ValueError("one complete period plus a marker is required")
    return next((i for i in range(len(row)-period-1, -1, -1)
                 if row[i] != row[i+period]), 0)


def values(g, d, rows):
    w, _, s = dimensions(g, d)
    offsets = [margin(row, w) for row in rows]
    if not offsets:
        raise ValueError("missing clock turn")
    return [offsets[0]//(2*s-15*d)] + [
        max(b-a, 0)//(3*s) for a, b in zip(offsets, offsets[1:])
    ]


def native(decoder, a, b, backend="auto", *flags):
    result = run([decoder, backend, *flags], input=f"{a}\n{b}\n", text=True, capture_output=True, check=True)
    engine, west = result.stdout.splitlines()
    if len(west) != len(a):
        raise RuntimeError("incomplete inverse result")
    return engine, west


def collect(row, starts, depth, checks, backend="auto", *, site=None):
    """Stream the ordinary light cone through orbit_fast without millions of Python tuples."""
    end = max(starts) + depth
    if not EXE.is_file():
        raise RuntimeError("build orbit_fast before doing the long replay")
    by_tick = {}
    for window in sorted(checks):
        by_tick.setdefault(window[0], []).append(window)
    spatial, bits = {}, {}
    # A stationary or westbound path. Its eastern site lies at site(t)+1.
    west = (408 if site is None else site(end))-end
    with TemporaryFile("w+t") as queries, TemporaryFile("w+b") as answers:
        queries.write(cone(row, west, 410+end)+"\n")
        for t in range(end+1):
            for _, j, n in by_tick.get(t, ()):
                queries.write(f"{t} {j-west-t} {n}\n")
            offset = (408 if site is None else site(t))-west-t
            if t in starts:
                queries.write(f"{t} {offset-depth} {depth+1}\n")
            queries.write(f"{t} {offset} 2\n")
        queries.seek(0)
        run([EXE, backend], stdin=queries, stdout=answers, check=True)
        answers.seek(0)
        engine = answers.readline().decode().strip()
        columns = bytearray()
        for t in range(end+1):
            for window in by_tick.get(t, ()):
                bits[window] = int(answers.readline())
            if t in starts:
                spatial[t] = answers.readline().decode().strip()[::-1]
            columns.extend(answers.read(3))
    if bits != checks or len(columns) != 3*(end+1) or set(columns[2::3]) != {10}:
        raise RuntimeError("missing or mismatched native samples")
    a, b = columns[0::3].decode(), columns[1::3].decode()
    return engine, spatial, bits, [(a[t:t+depth+1], b[t:t+depth+1]) for t in starts]


def replay(backend="auto"):
    # The active program n -> 3*n+1 on a single Rule 30 orbit.
    g, d, lines = 5, 1, ((3, 1),)
    w, t, s = dimensions(g, d)
    cells, itinerary = plan(g, lines, 0, 1)
    starts = [0, 3*t]
    depth = starts[-1]+w
    # The next clock really has its first low at stride one.
    q = itinerary[1]
    cells[q.time, 408+q.time-q.rays, 1] = 1
    cells[3*t, 408-3*s, 1] = 0
    cells[3*t, 408-3*s-w, 1] = 1
    engine, expected, bits, traces = collect(periodic(g, lines, 0), starts, depth, cells, backend)
    if trial(g, d, bits.__getitem__, 1) != itinerary:
        raise RuntimeError("unexpected pulse contact")
    with TemporaryDirectory() as folder:
        decoder = Path(folder) / "decode"
        src = Path(__file__).with_name("escort_wake_decode.cpp")
        run(["c++", "-std=c++17", "-O3", "-I", REPO_ROOT / "native", src, "-o", decoder],
            check=True)
        rows = []
        for date, (a, b) in zip(starts, traces):
            name, row = native(decoder, a, b, backend)
            if row != expected[date] or unpack(a[:1241], b[:1241]) != row[:1241]:
                raise RuntimeError("inverse strip disagrees with the starting row")
            rows.append(row)
    margins = [margin(row, w) for row in rows]
    observed = values(g, d, rows)
    if margins != [0, 3*s] or observed != [0, 1]:
        raise RuntimeError("incorrect register read")
    return engine, name, starts, starts[-1]+depth, depth+1, margins, observed


if __name__ == "__main__":
    print(replay(), flush=True)
