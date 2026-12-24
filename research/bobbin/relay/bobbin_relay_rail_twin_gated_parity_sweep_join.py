"""Watch two independent Rule 30 readers separate and test for a later meeting."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep as sweep
from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep_mark as marker
from research.general.orbits.orbits import sample


LAYOUTS = {3: (2, 2), 4: (1, 1), 6: (10, 2)}


def compact(width, j, c, *, backend="auto"):
    if width not in LAYOUTS or j not in range(0, 1 << width, 2):
        raise ValueError("invalid compact load")
    k, m = LAYOUTS[width]
    phase = 23*k+10+30*m-j
    return marker.mark(sweep.bank.launch(k, m, phase, c, backend=backend), width)


def pilot(mode, west):
    if mode is None:
        return 1, None
    dx, mode = marker.guide(mode, west)
    if mode >= 27:
        return 1-(mode-27), None
    return dx, mode


def reader(mode, east, west):
    """Each step sees only its own windows. The third return value is a log."""
    if mode == "ride":
        return 1, mode, None
    event = None
    if mode == "wait":
        packet = sweep.bank.head.read(east)
        if packet is None:
            return sweep.bank.head.move(east), mode, None
        event = packet
        mode = (packet[0], 0)
    p, state = mode
    if state < 21:
        return (-2 if p and state < 7 else -3), (p, state+1), event
    i = sweep.inspect(p, state-21, west)
    if i is None:
        return -4, (p, min(31, state+1)), None
    return 1-i, "ride", i


class Result(NamedTuple):
    backend: str
    alert: int
    paid: int
    guard: int
    lock: int
    scan: int
    target: int
    enable: int
    control: int
    meeting: int | None
    gap: int


def observe(row, budget, *, backend="auto"):
    top = 192
    qs = [(t, t-908-top, top-19) for t in range(budget+1)]
    engine, data = sample(row, qs, backend)

    def read(t, z, width):
        a = z-qs[t][1]
        if not 0 <= a <= len(data[t])-width:
            raise ValueError("incomplete recording")
        return data[t][a:a+width]

    x = y = -951
    a, b = "wait", 0
    first = lock = found = None
    for t in range(budget+1):
        if t and x == y and first is None:
            first = t
        if x < y or (first is not None and x != y):
            raise AssertionError("unexpected path crossing")
        xa, na, event = reader(a, read(t, x, 14), int(read(t, x-4, 5), 2))
        yb, nb = pilot(b, int(read(t, y-4, 5), 2))
        if b is not None and nb is None:
            lock = t
        if isinstance(event, tuple):
            alert = t
            p, c = event
        elif event is not None:
            found = t, x-event
        x, y = x+xa, y+yb
        a, b = na, nb
    if found is None or lock is None or found[0]+6 > budget:
        raise ValueError("no complete response")
    tick, z = found
    d = next(i for i in range(6) if read(tick+i, z+i+1, 1) == "0")
    old, control, gate = map(int, read(tick+d, z+d-1, 3))
    if gate or int(read(tick+d+1, z+d, 1)) != old ^ control:
        raise AssertionError("missing selected write")
    return Result(engine, alert, p, c, lock, tick, z, d, control, first, x-y)


def verify(width, j, c, *, backend="auto"):
    x = compact(width, j, c, backend=backend)
    k, m = LAYOUTS[width]
    base = 155*k+189*m+696
    got = observe(x, 100+15*base, backend=backend)
    paid = int(j != 0)
    changed = (1 << (width-1))-j//2-paid
    if (got.paid, got.guard, got.meeting is not None) != (paid, c, changed == 0):
        raise AssertionError((width, j, c, got))
    rank = (changed & -changed).bit_length() if changed else width+1
    taps = sweep.bank.taps(width+2)
    if got.scan-908-got.target != taps[rank] or got.gap != taps[-1]-taps[rank]:
        raise AssertionError("wrong terminal rays")
    if got.meeting is not None and got.meeting not in (got.scan, got.scan+1):
        raise AssertionError("false earlier contact")
    return got


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include all even rear inputs at width six")
    args = parser.parse_args()
    runs = meetings = 0
    for w in ((3, 4, 6) if args.full else (3, 4)):
        for j in range(0, 1 << w, 2):
            for c in range(2):
                got = verify(w, j, c)
                runs += 1
                meetings += got.meeting is not None
                if not c and j in (0, (1 << w)-2):
                    print(w, j, got, flush=True)
    print(runs, "launches,", meetings, "later meetings")


if __name__ == "__main__":
    main()
