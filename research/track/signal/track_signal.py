"""Raw eight-phase queue and a fourteen-tap moving comparison."""
from argparse import ArgumentParser
from collections import deque

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def encode(w, offset=0):
    cells = ("0"*offset+"1"+"0"*(7-offset), "0"*(offset+1)+"1"+"0"*(6-offset))
    return "".join(cells[int(b)] for b in binary(w))


def table(p):
    if not binary(p):
        raise ValueError("nonempty program word required")
    y0, y1 = (encode(b, 2)+"0000" for b in "01")
    return (y0, y1, encode("0"), encode("1"), y0, encode(p, 2)+"0000", "", "")


def body(w):
    return (1 << len(w))-1+(int(w[::-1], 2) if w else 0)


def trace(p, w, limit):
    """Yield every command including the first empty tape, if reached."""
    rules = table(p)
    q = deque(encode(w))
    for j in range(limit+1):
        tape = "".join(q)
        if (body(tape) % (1 << 14) == 0) != (not q):
            raise AssertionError((p, w, j, tape))
        yield j, tape
        if not q:
            return
        if q.popleft() == "1":
            q.extend(rules[j % 8])


def turn(p, state):
    phase, w = state
    if phase:
        return len(w) % 2 == 0, "".join("0" if b == "0" else p for b in w[1::2])
    return len(w) % 2 == 1, w[::2]


def replay(backend="auto"):
    """Test the comparison itself on an unloaded one-bit reference clock."""
    x = Row("1")
    width = 2*(1 << 14)+1
    mode, rows = sample(x, [(1 << i, (1 << i)+1-width, width)
                            for i in range(1, 15)], backend)
    taps = [r[:-1].rfind("1")+1-width for r in rows]
    if not all(a > b for a, b in zip([0]+taps, taps)) or taps[-1] < 1-width:
        raise AssertionError("missing reference tap")
    # A high with its next high at distance d has body valuation d.
    probes = ["", "0"]+["1"+"0"*(d-1)+"1" for d in range(1, 14)]
    start = taps[-1]
    waits = (0, 1, 7, 41, 173)
    points = sorted((2*body(w)+5+s, w, s) for w in probes for s in waits)
    _, rows = sample(x, [(t, t+start, 1-start) for t, _, _ in points], backend)
    values = {(w, s): r for (_, w, s), r in zip(points, rows)}
    for w in probes:
        for s in waits:
            r, v = values[w, s], values["", s]
            diff = next((i for i, a in enumerate(taps, 1) if r[a-start] != v[a-start]), None)
            if diff != (len(w) if w else None):
                raise AssertionError((w, s, diff))
    return mode, len(points)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("p")
    ap.add_argument("w")
    ap.add_argument("--limit", type=int, default=1000)
    args = ap.parse_args()
    for index, tape in trace(args.p, args.w, args.limit):
        pass
    print("last command sampled", index, "length", len(tape))
    print("unloaded clock replay", *replay())
