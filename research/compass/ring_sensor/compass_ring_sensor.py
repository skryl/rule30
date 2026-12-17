"""Absolute-site comparisons on the unmodified three-line Ring."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass.ring.compass_ring import BASE, P, clipped, distance, encode, launch
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head.pilot.watch_head_pilot import panel


SITE = 15


def band(n, later):
    if n < 0:
        raise ValueError("negative comparison index")
    return 4*n + 1 + int(later)


def date(n, later=False):
    return SITE + distance(band(n, later))


def column(word, tap, backend="auto", preparation="reduced"):
    """Exact samples through the arrival of a specified tap at site 15.

    'full' prepares the whole patch. 'direct' retains just the needed
    moving rays at every stage. 'reduced' also applies the proved lower
    period and uses the ordinary 13-phase exterior for the upper rays.
    """
    if tap < 0:
        raise ValueError("negative tap")
    width = distance(tap)
    s = launch(0, word)
    if preparation == "full":
        x = encode(word, backend)
    elif preparation == "direct":
        x = clipped(BASE, P*s+1, width)
    elif preparation == "reduced":
        low = clipped(BASE, P*(s % (2 << tap))+1, width)
        high = panel(s)
        x = Row(cone(low, -width, 0)+high.data, -width, "0", high.right)
    else:
        raise ValueError("expected full, direct or reduced preparation")
    name, data = sample(x, [(t, SITE, 1) for t in range(SITE+width+1)], backend)
    return name, "".join(data)


@lru_cache(maxsize=256)
def reference(prefix, later=False, backend="auto"):
    """One calibration bit on the Ring row of a proposed terminal prefix."""
    if not prefix:
        raise ValueError("expected a nonempty prefix")
    return column(prefix, band(len(prefix)-1, later), backend)[1][-1]


def recover(trace, backend="auto"):
    """Consume a finite column prefix. None means more samples are needed."""
    if len(trace) < 2:
        return None
    w = {"00": "", "10": "0", "01": "1"}[trace[:2]]
    while w:
        for later in (False, True):
            t = date(len(w)-1, later)
            if t >= len(trace):
                return None
            if trace[t] != reference(w, later, backend):
                w += "1" if later else "0"
                break
        else:
            return w
    return w


def meter(trace, backend="auto", confirm=False):
    """Return a signal time, or None. Uses a fixed external timing table.

    The fast version is exact on the delayed family. The confirmed version
    tests for the first one in phase two and is sound on all pilot inputs.
    """
    if trace[:1] != "1":
        return None
    n = 0
    while date(n) < len(trace):
        p = "0"*(n+1)
        if trace[date(n)] == reference(p, False, backend):
            if n % 3 != 1:
                return None
            if not confirm:
                return date(n)
            t = date(n, True)
            if t < len(trace) and trace[t] != reference(p, True, backend):
                return t
            return None
        n += 1
    return None


def covers(backend="auto"):
    """Replay 2,048 positions, 32 words and 512 start times on both axes."""
    name, data = sample(encode("", backend), [(t, -1097, 2052) for t in range(516)], backend)
    rows = [int(s[::-1], 2) for s in data]
    full = (1 << 2048)-1
    for temporal in (False, True):
        for p in range(32):
            seen = 0
            for t in range(512):
                mask = full
                for k in range(5):
                    u = rows[t+k] if temporal else rows[t] >> k
                    mask &= u if p >> k & 1 else ~u
                seen |= mask
            if seen != full:
                raise AssertionError(("missing word", temporal, p))
    return name


def delayed(d, backend="auto", preparation="reduced"):
    """The length is used only to generate a comparison, never by the meter."""
    if d < 0:
        raise ValueError("negative family index")
    n = 3*d+1
    rows = [column("000"*d+"00"+b, band(n, True), backend, preparation)
            for b in "01"]
    quiet, loud = [trace for _, trace in rows]
    first = next(t for t, bits in enumerate(zip(quiet, loud)) if bits[0] != bits[1])
    expected = (None, first, None, date(n, True))
    got = tuple(meter(trace, backend, confirm) for confirm in (False, True)
                for trace in (quiet, loud))
    if first != date(n) or got != expected:
        raise AssertionError(("delayed pair", d, first, got, expected))
    return rows[0][0], first, got[-1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--depth", type=int, default=0)
    parser.add_argument("--preparation", choices=["reduced", "direct", "full"],
                        default="reduced")
    args = parser.parse_args()
    print(covers(args.backend), "covered 2,048 sites on both axes")
    runner, early, checked = delayed(args.depth, args.backend, args.preparation)
    print(runner, "site", SITE, "first distinction", early, "confirmed signal", checked)
