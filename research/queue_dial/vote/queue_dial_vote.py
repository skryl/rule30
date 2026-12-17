"""Run Dial Vote's source and the local Poll interface separately."""
from argparse import ArgumentParser
from collections import deque
from math import prod

from research.general.orbits.orbits import sample
from research.queue_dial.train.queue_dial_train import phase
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import PACKET
from research.watch_head_canal.needle.watch_head_canal_needle import age


TABLE = ("1", "01", "0")
MASKS = tuple(format(i, "03b") for i in range(8))


def tape(m, mask):
    if m < 0 or mask not in MASKS:
        raise ValueError("invalid length or mask")
    a, b, c = mask
    return "001"*(3*m)+c+"0"+a+"00"+b+"01"


def source(m, mask):
    w = tape(m, mask)
    q = deque(w)
    k = 12*m+8
    a, b, c = map(int, mask)
    for i in range(k):
        if not q:
            raise AssertionError("premature drain")
        if q.popleft() == "1":
            q.extend(TABLE[i % 3])
    written = "".join(q)
    if written != "1"*c+"0"*(a+b)+"01":
        raise AssertionError("wrong generation")
    t = age(k, written)-age(0, w)
    if not (t > 0 and t % 2):
        raise AssertionError("wrong duration")
    loop = set()
    while q and (k % 3, tuple(q)) not in loop:
        loop.add((k % 3, tuple(q)))
        if q.popleft() == "1":
            q.extend(TABLE[k % 3])
        k += 1
    if bool(q) != (mask.count("1") < 2):
        raise AssertionError("wrong outcome")
    return t


def dates(m):
    times = {s: source(m, s) for s in MASKS}
    date = 2*prod(times.values())
    for t in times.values():
        if date % t or date//t % 4 != 2:
            raise AssertionError("strobe calibration")
    return date


def geometry(depth):
    if depth < 1517:
        raise ValueError("insufficient depth")
    b = 13+(depth+12) % 13
    r = b+13*((depth+41-41*b) % 2)
    t = depth+41-41*r
    if t < 0 or t % 2 or (8+t+r) % 13 != 11:
        raise AssertionError("bad placement")
    return r, t


def stage(depth, mask, backend="auto"):
    r, t = geometry(depth)
    ref = Row(f"{23992:b}"[::-1], 1, phase(8))
    start = 1-41*r
    name, (patch,) = sample(ref, [(t, start, 41*r+15+t)], backend)
    data = list(patch)
    for j, x in zip((24, 30, 41), mask, strict=True):
        data[j-1] = str(int(data[j-1]) ^ int(x))
    return name, Row("".join(data), 1, phase(11))


def replay(depth, backend="auto"):
    for mask in MASKS:
        name, x = stage(depth, mask, backend)
        a, b, c = map(int, mask)
        if (x[24], x[30], x[41]) != (1-a, 1-b, c):
            raise AssertionError("vote cells")
        take = [(i, 0, 2) for i in range(286)]+[(285, -41, 17)]
        _, rows = sample(x, take, backend)
        if mask.count("1") >= 2:
            if rows.index("01") != 156 or int(rows[-1][::-1], 2) != 2*PACKET:
                raise AssertionError("missing packet")
        elif "01" in rows:
            raise AssertionError("failed lock")
        for bit, pin in enumerate((24, 30, 41)):
            _, y = stage(depth, format(int(mask, 2) ^ (4 >> bit), "03b"), backend)
            if sum(s != u for s, u in zip(x.data, y.data, strict=True)) != 1 or x[pin] == y[pin]:
                raise AssertionError("intervention mismatch")
    return name


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--rounds", type=int, default=127)
    args = parser.parse_args()
    print(f"common contact date has {dates(args.rounds).bit_length()} binary digits")
    print(f"{replay(1550, args.backend)} checked all eight vote rows")
