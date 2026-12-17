"""Two-tick westward contact around an externally identified moving tap."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words
from research.track.span.track_span import age


def hit(before, after):
    """Only the two positions strictly west of the candidate are needed."""
    return before[1] == "0" and after[0] != before[0]


def replay(header="0", backend="auto"):
    """Unmodified short-header orbits. Read every permitted pair window."""
    x = Row("1"+header+"1")
    stride = 1 << len(header)
    queries = []
    for j in range(1, 7):
        t = stride << (j+1)
        _, (r,) = sample(x, [(t, -t, 2*t)], backend)
        if "1" not in r:
            raise AssertionError("missing tap")
        tap = r.rfind("1")-2*t
        for w in words(2):
            for k in range(3):
                time = stride*(age(j, w)+(1 << j)+(k << (j+2)))
                for s in range((j+1)//2):
                    queries.append((time+s, time+s+tap, w, j, k, s))
    windows = sorted({win for t, i, *_ in queries for win in
                      [(t, i-2, 2), (t+1, i-1, 2), (t+2, i, 1)]})
    mode, data = sample(x, windows, backend)
    raw = dict(zip(windows, data, strict=True))
    for t, i, w, j, k, s in queries:
        a, b, c = (raw[t, i-2, 2], raw[t+1, i-1, 2], raw[t+2, i, 1])
        if hit(a, b)+hit(b, c) != int(w[:1] != "0"):
            raise AssertionError((t, i, w, j, k, s))
    return mode, len(queries)


if __name__ == "__main__":
    print("moving windows", *replay())
