"""Measure the delay of a westbound pair relative to the Escort front.

The replay has one autonomous forward trajectory. Both readout windows
are chosen from the known clock events, not inferred by the decoder.
"""

from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from research import REPO_ROOT
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import (
    periodic, plan, trial,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake import (
    collect, dimensions, margin, native,
)


def site(t):
    return 408 - 7*t//15


def unpack(a, b):
    """Reference inverse. Both windows start on phase zero of the same path."""
    if not a or len(a) != len(b) or set(a+b) - set("01"):
        raise ValueError("expected two equally long nonempty bit strings")
    x, y = int(a[::-1], 2), int(b[::-1], 2)
    steps = int("".join("1" if site(t+1) < site(t) else "0"
                        for t in reversed(range(len(a)))), 2)
    prefix = []
    for _ in range(len(a)):
        prefix.append(str(x & 1))
        following = ((x >> 1) & ~steps) | ((y >> 1) & steps)
        x, y = following ^ (x | y), x
    return "".join(prefix)


def units(g, d):
    w, t, speed = dimensions(g, d)
    loss = speed - 7*(t//15)
    return w, 2*loss - 22*d, 3*loss


def readings(g, d, rows):
    """Read the input and its successors from ordered strips of recovered bits."""
    w, base, pitch = units(g, d)
    offsets = [margin(row, w) for row in rows]
    if not offsets:
        raise ValueError("missing clock turn")
    return [offsets[0]//base] + [max(b-a, 0)//pitch for a, b in zip(offsets, offsets[1:])]


def replay(backend="auto"):
    g, d, lines = 5, 1, ((3, 1),)
    w, t, s = dimensions(g, d)
    _, _, pitch = units(g, d)
    cells, itinerary = plan(g, lines, 0, 1)
    starts = [0, 3*t]
    depth = pitch + w
    q = itinerary[1]
    cells[q.time, 408+q.time-q.rays, 1] = 1
    cells[3*t, 408-3*s, 1] = 0
    cells[3*t, 408-3*s-w, 1] = 1
    engine, expected, bits, traces = collect(
        periodic(g, lines, 0), starts, depth, cells, backend, site=site)
    if trial(g, d, bits.__getitem__, 1) != itinerary:
        raise RuntimeError("unexpected pulse contact")
    with TemporaryDirectory() as folder:
        decoder = Path(folder) / "decode"
        src = Path(__file__).with_name("escort_wake_decode.cpp")
        run(["c++", "-std=c++17", "-O3", "-I", REPO_ROOT / "native", src, "-o", decoder],
            check=True)
        rows = []
        for date, (a, b) in zip(starts, traces):
            name, row = native(decoder, a, b, backend, "--sweep")
            if row != expected[date] or unpack(a[:1241], b[:1241]) != row[:1241]:
                raise RuntimeError("inverse strip disagrees with the starting row")
            rows.append(row)
    margins = [margin(row, w) for row in rows]
    observed = readings(g, d, rows)
    if margins != [0, pitch] or observed != [0, 1]:
        raise RuntimeError("incorrect register read")
    return engine, name, starts, starts[-1]+depth, depth+1, margins, observed


if __name__ == "__main__":
    print(replay(), flush=True)
