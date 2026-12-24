"""First occupied record, conditional write, comparison and two gates.

All inputs are literal initial cells. The suffix may be chosen separately.
"""

from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def initial(records, old, suffix=""):
    west = "".join(
        "00000000" if value is None else "000000"+str(value)+"1"
        for value in reversed(records)
    )
    return Row(west+"11001000"+str(old)+"1"+suffix, -len(west))


def read(records, old, suffix="", backend="auto"):
    row = initial(records, old, suffix)
    k = next((i for i, value in enumerate(records) if value is not None), None)
    expected = None if k is None else 4*k+5
    limit = expected+2 if k is not None else 4*len(records)+17
    windows = [(t, 6-t, 8) for t in range(limit+1)]
    name, trace = sample(row, windows, backend)
    event = next((t for t, cells in enumerate(trace) if cells[3] == "0"), None)
    if event != expected:
        raise AssertionError(("event", expected, event))
    if event is None:
        return name, None
    b = records[k]
    before, at, after, last = trace[event-1:event+3]
    if before[:4] != f"{1-b}1{old}1" or at[2:5] != f"{b}0{1-old}":
        raise AssertionError(("write", k, b, old, before, at))
    if after[3:8] != f"{b}{int(old == b)}{1-old}{old}1":
        raise AssertionError(("compare", k, b, old, after))
    if last[5:8] != f"{1-(old|b)}{old^b}{old}":
        raise AssertionError(("gates", k, b, old, last))
    return name, (event, b, int(old == b), last[5:8])


def parity(n, backend="auto"):
    """Check raw state, its dependence on the old bit and full-table parity."""
    times = range(4*n+1, 4*n+10)
    counts = [0]*len(times)
    for flags in product((None, 0), repeat=n):
        pair = []
        windows = [(t, 8-t, 1) for t in times]
        for v in (0, 1):
            name, values = sample(initial(flags, v), windows, backend)
            pair.append(values)
            for i, bit in enumerate(values):
                counts[i] ^= int(bit)
        for a, b in zip(*pair):
            if (a != b) != all(c is None for c in flags):
                raise AssertionError(("erase", n, flags))
    if counts != [1]*len(times):
        raise AssertionError(("parity", n))
    return name, counts


if __name__ == "__main__":
    for w in product((None, 0, 1), repeat=4):
        for v in (0, 1):
            read(w, v, "1010")
    print("162 short rows passed", flush=True)
    for v, b in product((0, 1), repeat=2):
        print(v, b, read([None]*8192+[b, 1, 0], v, "01110"), flush=True)
    print("empty", read([None]*8192, 1, "1011"), flush=True)
    print("parity", parity(7), flush=True)
