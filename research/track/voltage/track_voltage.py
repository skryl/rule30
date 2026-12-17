"""Track warning in the command clock, plus direct short-header voltage tests."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words
from research.track.signal.track_signal import trace
from research.track.span.track_span import age, scales

TEN = "1"+"0"*9


def rings(p, w, limit=500):
    """Source and edge arithmetic only. The native check is separate."""
    hits = []
    for j, tape in trace(p, w, limit):
        a = age(j, tape)
        lo, hi = scales(a)
        probe = ((a+(1 << lo)) >> (lo+1)) & 1
        if probe != (tape[:1] != "0"):
            raise AssertionError("head mismatch")
        if probe and hi-lo == 11:
            if tape != TEN or a != 2053 << j:
                raise AssertionError((j, tape))
            hits.append(j)
    return hits, j if not tape else None


def voltage(header="0", backend="auto"):
    """The actual Rule 30 tap. Short independent headers, no input edits."""
    if not header or set(header)-set("01"):
        raise ValueError("a binary header is required")
    x = Row("1"+header+"1")
    stride = 1 << len(header)
    taps = []
    for j in range(5):
        t = stride << (j+1)
        _, (r,) = sample(x, [(t, -t, 2*t)], backend)
        if "1" not in r:
            raise AssertionError("tap missing")
        taps.append(r.rfind("1")-2*t)
    points = [(stride*(age(j, w)+(1 << j)), j, w)
              for j in range(5) for w in words(4)]
    for w in (TEN, "01"+"0"*8, "0"*10):
        points.append((stride*(age(0, w)+1), 0, w))
    points.sort()
    mode, cells = sample(x, [(t, t+taps[j], 1) for t, j, _ in points], backend)
    for (_, _, w), bit in zip(points, cells, strict=True):
        if bit != (w[:1] or "1"):
            raise AssertionError((w, bit))
    return mode, len(points)


if __name__ == "__main__":
    print("raw queue warnings and first empty", rings("00100", "0"))
    print("short-header tap checks", *voltage())
