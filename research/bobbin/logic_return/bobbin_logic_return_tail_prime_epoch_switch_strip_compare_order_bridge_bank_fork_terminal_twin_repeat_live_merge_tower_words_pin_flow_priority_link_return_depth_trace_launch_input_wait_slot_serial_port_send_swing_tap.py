"""A four-bit selector routes the next read on one autonomous Rule 30 row."""

from itertools import product

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

HEADER = format(0x3A6F09B21CBAC73, "058b")[::-1]
PERIOD = 524288
WINDOW = 32


def board(w, k, b, c, tail=""):
    pins = "".join(map(str, (w, k, b, c))) + tail
    if len(pins) != 4+len(tail) or set(pins)-set("01"):
        raise ValueError("expected four bits and a binary tail")
    return Row(pins[::-1] + HEADER, -45-len(pins))


def step(w, k, b, c):
    return 1-w, k ^ (1-w), b ^ k ^ w, c ^ (1-(k if w else b))


def probes(t):
    # First row includes the entire key and two cells behind
    # the furthest marker covered by the two moving sensors.
    yield t, t-50-2*WINDOW, len(HEADER)+5+2*WINDOW
    for u in range(1, WINDOW+2):
        yield t+u, t-50-u, 5


def scan(rows):
    """Decode the first departure, then compare with direct cell samples."""
    head, *rays = rows
    if not head.endswith(HEADER):
        raise AssertionError("controller missing")
    w, k, b, *data = map(int, head[:-len(HEADER)][::-1])
    c, v, y = data[:3]
    front = y ^ ((b | k) & (c == v))
    if int(rays[1][3]) != front:
        raise AssertionError(("two-tick write", rows[0], rays[1]))
    if (int(rays[0][3]) ^ (b | k)) != c:
        raise AssertionError("wire to first test")
    for t, r in enumerate(rays[:-1], 1):
        left, right = int(r[2]) ^ b, int(r[3]) ^ (b | k)
        if not (left or right):
            continue
        d = 2*t-right
        if data.index(1)+1 != d:
            raise AssertionError(("distance", d, data))
        u, x = data[d:d+2]
        if (int(r[right+1]), int(r[right])) != (u ^ (t & 1), x ^ (t & 1)):
            raise AssertionError(("phase", d, u, x, r))
        passed = (b | k) if right else b
        result = int(rays[t][2+right])
        if result != (x ^ (u if passed else ((t+1) & 1))):
            raise AssertionError(("write", d, passed, u, x, result))
        return (w, k, b, c), (d, u, x, result)
    raise ValueError("increase WINDOW to include the first departure")


def initial(w, k, b, c, tail):
    return scan(sample(board(w, k, b, c, tail), probes(0), "python")[1])


def replay(w, k, b, c, tail="", turns=1, backend="auto"):
    if turns < 1:
        raise ValueError("positive number of turns required")
    windows = []
    for n in range(turns):
        t = PERIOD*n
        windows.append((t+24960, t+24960-49, 1))
        windows.extend(probes(t+PERIOD))
    name, raw = sample(board(w, k, b, c, tail), windows, backend)
    reads = []
    for n in range(turns):
        i = n*(WINDOW+3)
        actual, read = scan(raw[i+1:i+WINDOW+3])
        if (read[0] == 1) != (c == (k if w else b)):
            raise AssertionError(("address choice", n+1, actual, read))
        w, k, b, c = step(w, k, b, c)
        if actual != (w, k, b, c) or int(raw[i]) != c:
            raise AssertionError(("selector return", n+1, actual, raw[i]))
        reads.append(read)
    return name, reads


if __name__ == "__main__":
    if not EXE.is_file():
        raise SystemExit("Build orbit_fast for the long traces")
    for pins in product((0, 1), repeat=4):
        print(pins, replay(*pins, tail="1101010"), flush=True)
    name, visits = replay(0, 0, 1, 0, turns=24)
    if [visits[n-1] for n in (4, 8, 16, 24)] != [
        (1, 0, 1, 1), (5, 1, 1, 0), (6, 0, 1, 1), (5, 0, 1, 1)
    ]:
        raise AssertionError(visits)
    print(name, list(enumerate(visits, 1)))
