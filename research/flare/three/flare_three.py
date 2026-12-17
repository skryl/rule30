"""A fixed western plate and two genuine Match source suffixes.

The reference shaper uses three successive inverters on the low contact.
The live branch instead closes a separate shield west of that contact.
"""

import argparse
from functools import lru_cache

from research.flare.first.flare_first import bit
from research.flare.inverter.flare_inverter import TICK, back, past, replay, source
from research.flare.pin.flare_pin import KEY, place
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def location(t, depth=3):
    return place(t+depth)+depth


def build(z, t, depth=3):
    """Realize the reference installation at an arbitrary positive depth."""
    if z < 0 or t < 0 or depth < 1:
        raise ValueError("expected nonnegative packed data and tick, positive depth")
    a = location(t, depth)
    start = a-t
    v, w = past(z, t)
    extra = ""
    for i in range(depth):
        n = t+i
        v, w = back(v, w, 0, n), v
        r, v = back(v, w, 1, n), v
        extra = str(((r & 1) if n else 1))+str(v & 1)+extra
        v, w = r | (1 << n), v
    n = t+depth
    western = bytearray()

    @lru_cache(maxsize=143)
    def clock(p):
        s = "".join(str(bit(p+40*u)) for u in range(143))
        return int((s*((n+142)//143))[:n][::-1], 2)

    for d in range(1, 31*n+10):
        dest = int(KEY[9-d]) if d <= 9 else bit(92-d)
        v, w = back(v, w, dest, n), v
        western.append(48+(v & 1))
        j = start-2*depth-d
        # Earlier columns are forced when two entire histories already
        # coincide with the pure western clock, at its correct phase.
        if d >= 11 and v == clock((38+j) % 143) and w == clock((39+j) % 143):
            break
    left = "".join(str(bit(38+j-1-i)) for i in range(143))
    return Row(western[::-1].decode("ascii")+extra+f"{z:b}"[::-1], j, left)


SITE = location(TICK)
START = SITE-TICK
DUE = TICK+2*SITE-6
SHIELD = 2990708
WIDTH = 42


@lru_cache(maxsize=1)
def plate():
    """Compile one fixed reference, then discard its eastern data."""
    x = build(source("10"), TICK)
    return Row(x.data[:START-x.start], x.start, x.left)


def row(raw):
    z = source(raw)
    w = plate()
    data = f"{z:0{WIDTH}b}"[::-1]
    if w.start+len(w.data) != START or len(data) != WIDTH:
        raise AssertionError("source does not meet plate")
    return Row(w.data+data, w.start, w.left)


def ambient(t, lo, n):
    cycle = "".join(str(bit(38+lo+i+39*t)) for i in range(143))
    return (cycle*((n+142)//143))[:n]


def checkpoint(x, raw, backend="auto", *, flip=False):
    """Check the whole disturbed part of the west and the exact terminal word."""
    t = TICK+3
    lo = x.start-t-1
    if raw == "10":
        j, expected = SITE-12, KEY+str(int(not flip))
    elif raw == "01":
        j, expected = SHIELD, "111010011"
    else:
        raise ValueError("expected 10 or 01")
    veto = (TICK, SITE) if flip else None
    windows = [(TICK+k, SITE-k, 1) for k in range(4)]
    windows.extend([(t, lo, j-lo), (t, j, len(expected))])
    name, values = sample(x, windows, backend, flip=veto)
    west, word = values[-2:]
    if west != ambient(t, lo, j-lo) or word != expected:
        raise AssertionError(("incorrect western checkpoint", word, expected))
    # Sampling the original contact precedes a possible intervention.
    if raw == "10" and "".join(values[:4]) != ("0010" if flip else "0101"):
        raise AssertionError(("inverters", values[:4]))
    return name, j, word


def check(backend="auto", *, scan=False):
    x, y = row("10"), row("01")
    if x.start != y.start or x.left != y.left or x.data[:-WIDTH] != y.data[:-WIDTH]:
        raise AssertionError("western preparation depends on input")
    edits = sum(a != b for a, b in zip(x.data, y.data))
    print(f"common west [{x.start}, {START}), source edits {edits}", flush=True)
    for raw, r in (("10", x), ("01", y)):
        visits = replay(r, raw, backend, contact_site=SITE)
        print(raw, "adaptive visits", visits, flush=True)
        for flip in (False, True):
            name, j, word = checkpoint(r, raw, backend, flip=flip)
            print(raw, "flipped" if flip else "normal", name, j, word, flush=True)
            if scan:
                veto = (TICK, SITE) if flip else None
                _, seen = first(r, "00", DUE, name, site=2, vertical=True, flip=veto)
                if seen != (DUE if raw == "10" and not flip else None):
                    raise AssertionError(("unexpected alarm", raw, flip, seen))
                print("first vertical 00 through", DUE, seen, flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--scan", action="store_true", help="also replay all four full site-2 traces")
    args = cli.parse_args()
    check(args.backend, scan=args.scan)
