"""Read the current western word and test the conditional spacing decisions."""

from itertools import product

from research.coupler.stripe_valve.coupler_stripe_valve import device
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def field(v, d, q):
    if any(x not in (0, 1) for x in (v, d, q)):
        raise ValueError("expected binary offset and load cells")
    j = 15+v
    cells = "110001110100111000"
    cells = cells[:j]+str(int(d))+str(int(q))+cells[j+2:]
    return Row(cells, 0, "01", "101000")


def frame(cells):
    """Count complete 01 pairs after site zero and drop trailing blanks."""
    if cells[0] != "1" or not cells.endswith("000"):
        raise AssertionError("need the entire finite region")
    i = 0
    while cells[2*i+1:2*i+3] == "01":
        i += 1
    return i, cells[2*i+1:].rstrip("0")


def previous(word):
    """Invert from blank east, removing any extra complete western pairs."""
    a = b = 0
    out = []
    for bit in reversed("101"+word):
        a, b = int(bit) ^ (a | b), a
        out.append(str(a))
    raw = "".join(reversed(out))
    j = 0
    while raw[j:j+2] == "01":
        j += 2
    return raw[j:]


def stop(word):
    return word[:10].ljust(10, "0") in ("1000111100", "1000111010")


def decode(v, word, limit):
    """Reverse a bounded number of steps, stopping on the first gate."""
    if v not in (0, 1) or limit < 0:
        raise ValueError("bad offset or inverse budget")
    for i in range(limit+1):
        if stop(word):
            n = len(word)
            d, q = (n != 13, n != 12) if v == 0 else (n != 16, n != 13)
            lead = (8 if v else 10) if d and q else 3
            return int(d), int(q), i-lead
        word = previous(word)
    return None


def replay(v, d, q, ticks=200, backend="auto", enclosed=False):
    if ticks < 24:
        raise ValueError("use at least 24 ticks")
    if enclosed:
        x, charge = device(5, v, d, q, 3)
        if ticks-4+10 > charge:
            raise ValueError("window extends beyond the guaranteed flight")
    else:
        x = field(v, d, q)
    windows = [(t, 0, 21+t) for t in range(4, ticks+1)]
    engine, rows = sample(x, windows, backend)
    if int(rows[6][17]) != (d | q):
        raise AssertionError("wrong OR at tick ten")
    states = [frame(s) for s in rows]
    events = []
    for u, (i, word) in enumerate(states):
        if d or q:
            if stop(word):
                raise AssertionError(("false inverse stop", u))
        elif word != ("" if u % 2 else "1"):
            raise AssertionError(("idle", u, word))
        if u and previous(word) != states[u-1][1]:
            raise AssertionError(("lost information", u))
        if not word.startswith("0010") or u+4 >= len(rows):
            continue
        j = 2*i+1
        if (rows[u+1][j+2] != "1" or rows[u+2][j:j+4] != "0000"
                or rows[u+3][j+2] != "0" or rows[u+4][j+1] != "1"):
            raise AssertionError(("failed feedback", u))
        mid, after = states[u+2], states[u+4]
        if mid[0] != i or len(mid[1]) != len(word)+2:
            raise AssertionError(("failed hold", u))
        route = {"00": "ready", "01": "clear", "10": "high", "11": "high"}[
            rows[u+2][j+4:j+6]]
        if route == "clear":
            advance, growth = 2, 0
        else:
            advance, growth = 1, 2
            head = "00" if route == "ready" else "110"
            if not after[1].ljust(3, "0").startswith(head):
                raise AssertionError(("wrong head", u, route))
        if after[0] != i+advance or len(after[1]) != len(word)+growth:
            raise AssertionError(("wrong exit", u, route))
        events.append((u+4, i, route))
    if d or q:
        budget = ticks-4+((10-v*2) if d and q else 3)
        if decode(v, states[-1][1], budget) != (d, q, ticks-4):
            raise AssertionError("final inverse did not recover load and age")
    if v:
        first = next((event for event in events if event[0] > 10), None)
        expected = {(0, 0): None, (0, 1): (16, 8, "clear"),
                    (1, 0): (15, 7, "ready"), (1, 1): (17, 7, "high")}[d, q]
        if first != expected:
            raise AssertionError(("incorrect first dispatch", first))
    return engine, states, events


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ticks", type=int, default=200)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for v, d, q in product(range(2), repeat=3):
        name, frames, log = replay(v, d, q, args.ticks, args.backend)
        print(f"{name}  offset={v}  load={d}{q}  width={len(frames[-1][1])}"
              f"  tests={len(log)}  exits={sorted({entry[2] for entry in log})}")
