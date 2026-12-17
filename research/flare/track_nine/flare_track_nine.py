"""Compare the raw eight-rule source with one finite patch on Flare's period 143.

Unary controls at fixed sites choose any of J+1 possible pulse dates.
The gates copy single bits without running the source. The three contacts
all tap the same wave, so this family does not supply a general sender.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.flare_mill.compass_queue_flare_mill import first_end
from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay
from research.double_relay.watch_beat.double_relay_watch_beat import first_break
from research.flare.first.flare_first import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PAYLOAD = "1"*9


def fields(b, e, extent):
    if (b not in ("0", "1") or set(e)-{"0", "1"} or "01" in e or
            extent < max(5, 4*len(e)) or (9*extent+1) & (9*extent)):
        raise ValueError("requires a veto bit, unary timing bits and 9*extent+1 a power of two")


def source(b, e, extent=7):
    fields(b, e, extent)
    m = extent-len(e)
    return "0".join("0"+b+"".join(a+"1" for a in e)+"1"*(2*m+1))


def install(b, e, extent=7):
    """Fixed support for one width and number of timing bits. No command replay."""
    fields(b, e, extent)
    d = 7*extent-len(e)+1
    base = 153+143*d
    end = base+143*len(e)
    left = "".join(str(bit(38+270-i)) for i in range(143))
    right = "".join(str(bit(38+end+1+i)) for i in range(143))
    patch = [str(bit(38+i)) for i in range(271, end+1)]
    patch[0] = b
    patch[base-271::143] = ("1" if a == "0" else "0" for a in e+"0")
    return Row("".join(patch), 271, left, right)


@dataclass(frozen=True)
class Reading:
    width: int
    requests: int
    triple: int | None
    empty: int | None
    first_00_end: int | None
    through: int
    backend: str


def run(b, e, extent=7, *, backend="auto"):
    w = source(b, e, extent)
    row = install(b, e, extent)
    limit = 7*extent+1
    end = 303+286*limit
    windows = [(t, 1, 2) for t in range(end+1)]
    windows += [(46+286*i+j, 131-j, 1) for i in range(limit+1) for j in range(3)]
    windows.sort()
    name, readings = sample(row, windows, backend)
    trace = "".join(s[-1] for s in readings if len(s) == 2)
    pins = "".join(s for s in readings if len(s) == 1)
    alarm = first_end(trace, "00")
    if first_break(trace) != alarm:
        raise AssertionError("clock and pair disagree")
    tag = replay(PAYLOAD, w, 40*len(w)+64*limit+1)
    highs = set(tag.highs)
    requests = 0
    triple = None
    for i in range(limit+1):
        if alarm is not None and alarm < 46+286*i:
            break
        j = 40*len(w)-30+64*i
        raw = "".join("1" if j+k in highs else "0" for k in (0, 10, 20))
        if raw != pins[3*i:3*i+3]:
            raise AssertionError(("contact", i, raw, pins[3*i:3*i+3]))
        requests += 1
        if raw == "111":
            triple = i
    if b == "0":
        expected = limit-len(e)+e.count("1")
        if (triple, alarm, tag.empty) != (expected, 303+286*expected, 40*len(w)+64*expected):
            raise AssertionError("wrong alarm or empty date")
    elif any(r is not None for r in (triple, alarm, tag.empty)):
        raise AssertionError("unexpected live report")
    return Reading(len(w), requests, triple, tag.empty, alarm, end, name)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("veto", nargs="?", default="0")
    p.add_argument("unary", nargs="?", default="1")
    p.add_argument("--extent", type=int, default=7)
    args = p.parse_args()
    print(run(args.veto, args.unary, args.extent))
