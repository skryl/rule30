"""One head tap plus edge geometry. The launches are still scheduled externally."""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words
from research.track.signal.track_signal import body, encode, table


def age(j, tape):
    return (2*body(tape)+5) << j


def scales(a):
    """Indices only. The head is supplied separately by a calibrated tap."""
    if a < 1:
        raise ValueError("positive edge distance required")
    return (a & -a).bit_length()-1, a.bit_length()-1


def answer(j, m, high, appendant):
    if not high:
        return 3 << j
    if m == j+2:
        return None
    return (1 << j)+(body(appendant) << m)


def symbolic(p, w, limit):
    """Check the observation arithmetic. No time evolution here."""
    rules = table(p)
    a = age(0, encode(w))
    for _ in range(limit+1):
        j, m = scales(a)
        # The calibration theorem. This substitute for the tap also
        # shows why a reader which knows exact age could do all the work.
        high = (a >> (j+1)) & 1 == 0
        d = answer(j, m, high, rules[j % 8])
        yield a, high, d
        if d is None:
            return
        a += d


def replay(header="01", backend="auto"):
    """Actual Rule 30 probes with a short literal header. No Track table."""
    if not header or set(header)-set("01"):
        raise ValueError("expected a nonempty binary header")
    x = Row("1"+header+"1")
    stride = 1 << len(header)
    ranks = range(4)
    ticks = [stride << (j+1) for j in ranks]
    mode, refs = sample(x, [(t, -t, 2*t+1) for t in ticks], backend)
    taps = []
    for t, r in zip(ticks, refs):
        if r[-1] != "1" or "1" not in r[:-1]:
            raise AssertionError("no calibrated tap")
        taps.append(r[:-1].rfind("1")-2*t)
    points = sorted((stride*age(j, w), j, w) for j in ranks
                    for w in words(4) if not w.endswith("1"))
    _, rows = sample(x, [(t, -t-1, 2*t+len(header)+3) for t, _, _ in points], backend)
    empty = {j: r[1+2*t+taps[j]] for (t, j, w), r in zip(points, rows) if not w}
    for (_, j, w), r in zip(points, rows):
        # Positions are relative to the east framing one.
        east = r.rfind("1")-len(header)-1
        if r.index("1") != 1 or r[east:] != x.data:
            raise AssertionError("edge or header changed")
        a, extra = divmod(east-r.index("1"), 2*stride)
        if extra or scales(a)[0] != j:
            raise AssertionError("invalid geometry")
        _, m = scales(a)
        high = r[east+taps[j]] == empty[j]
        d = answer(j, m, high, r[east+1:-1])
        want = None if not w else age(j+1, w[1:]+(header if w[0]=="1" else ""))-a
        if high != (not w or w[0]=="1") or d != want:
            raise AssertionError((w, j, high, d, want))
    return mode, len(points)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("p")
    ap.add_argument("w")
    ap.add_argument("--limit", type=int, default=300)
    args = ap.parse_args()
    for a, high, d in symbolic(args.p, args.w, args.limit):
        pass
    print("last symbolic command", scales(a)[0], "empty", d is None)
    print("short-header probes", *replay())
