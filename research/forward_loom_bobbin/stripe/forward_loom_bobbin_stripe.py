"""Bobbin inputs as individual bits on one stationary Canal oscillator."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, TABLE, scan, send
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET, SAFE
from research.watch_head_canal.needle.watch_head_canal_needle import age
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT

GROUP = 3731
HEADER = "".join(TABLE)
STEPS = (122, 282, 236, 135, 285)
STATIONS = (3, 20, 39, 57, 75)
OFFSETS = (20, 69, 36, 44, 52)


def pos(j):
    return 143+746*j+j//5


def sentinel(n):
    return 5*(n//5+1)+3


def encode(w):
    """Write every bit literally on the same stock, without scanning for a high."""
    n = len(binary(w))
    roof = GROUP*(n//5+2)
    patch = list((RIGHT*(roof//533))[:-1])
    for j, b in enumerate(w):
        if patch[pos(j)-1] != "0":
            raise AssertionError("occupied data site")
        patch[pos(j)-1] = b
    patch[pos(sentinel(n))-1] = "1"
    return Row("".join(patch)+"1"+"0"*(n % 5)+HEADER, 1, LEFT)


def decode(row):
    """Read the first raised boundary, the short gap, then the literal cells."""
    q = 0
    while not row[GROUP*q]:
        if GROUP*q > row.start+len(row.data):
            raise ValueError("missing end marker")
        q += 1
    for r in range(5):
        d = GROUP*q+1+r
        if row[d]:
            break
    else:
        raise ValueError("missing header")
    if q < 2 or "".join(str(row[d+j]) for j in range(21)) != HEADER:
        raise ValueError("invalid header")
    n = 5*(q-2)+r
    return "".join(str(row[pos(j)]) for j in range(n)), d


def domain(w):
    """Promise in the Lean stationary equivalence theorem."""
    s = {j % 5 for j, b in enumerate(binary(w)) if b == "1"}
    return s <= {3} or len(w) % 5 == 4 and 3 not in s


def classify(w, generations=20, cap=100_000):
    """Independent FIFO check. Return None if neither criterion fires within budget."""
    s = scan(0, w)
    for _ in range(generations+1):
        if not s.ones:
            return True
        if s.write == 4 and 3 not in s.ones:
            return False
        if len(s.ones) > cap:
            return None
        s = send(*s)
    return None


def dates(w, count):
    """Symbolic source dates only, with no claim of a raw replay up to each date."""
    start = age(0, w)
    for k, (_, tape) in enumerate(SOURCE.states(w, count)):
        yield k, 256*(age(k, tape)-start), tape


@dataclass(frozen=True)
class Reading:
    backend: str
    first_high: int | None
    post: int
    contact: int
    hops: int
    pair: int | None
    triple_ends: int | None
    through: int
    promised: bool
    fifo_drains: bool | None


def replay(w, *, backend="auto", through=None):
    """Sample every ordinary tick at zero, plus the pulse route or lock certificate."""
    row = encode(w)
    decoded, root = decode(row)
    if decoded != w or int(HEADER[::-1], 2) != 0xc0881:
        raise AssertionError("layout")
    j = w.find("1")
    nearest = j if j >= 0 else sentinel(len(w))
    group, r = divmod(nearest, 5)
    steps = STEPS[r]
    distance = 91*group+STATIONS[r]
    d = 41*distance
    if d+OFFSETS[r] != pos(nearest):
        raise AssertionError("coordinates")
    hit = r == 3
    expected = steps+129*distance if hit else None
    limit = expected+1 if hit else steps+13
    end = limit if through is None else max(limit, through)

    pairs = [(t, 0, 2) for t in range(end+1)]
    points = [(steps+129*i, d-41*i+1, 16) for i in range(distance+1)] if hit else []
    headers = [(t, root+t, 21) for t in range(0, end+1, 256)]
    entrance = (steps, d+1, 11)
    qs = sorted(pairs + points + headers + [entrance])
    engine, data = sample(row, qs, backend)
    obs = dict(zip(qs, data))
    if any(obs[u] != HEADER for u in headers):
        raise AssertionError("moving program")
    if any(int(obs[u][::-1], 2) != PACKET for u in points):
        raise AssertionError("regeneration")
    if not hit and int(obs[entrance][::-1], 2) not in SAFE:
        raise AssertionError("failed lock")
    pair = next((t for t, i, k in pairs if obs[t, i, k] == "01"), None)
    series = "".join(obs[u][0] for u in pairs)
    mismatch = next((t for t, b in enumerate(series)
                     if int(b) != CLOCK >> ((11+t) % 13) & 1), None)
    low = series.find("000")
    triple = None if low < 0 else low+2
    loss = expected+1 if hit else None
    if (pair, triple, mismatch) != (expected, loss, loss):
        raise AssertionError(("clock", pair, triple, mismatch, expected))
    source = classify(w)
    if domain(w) and source is not None and source is not hit:
        raise AssertionError(("domain", w, source, hit))
    return Reading(engine, None if j < 0 else j, d, steps, distance if hit else 0,
                   pair, triple, end, domain(w), source)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape")
    parser.add_argument("--dates", type=int, default=0, help="symbolic commands to show")
    parser.add_argument("--through", type=int, help="extend raw observation through this tick")
    args = parser.parse_args()
    print(replay(args.tape, through=args.through))
    if args.dates:
        for k, t, w in dates(args.tape, args.dates):
            print("symbolic", k, t, w or "empty")


if __name__ == "__main__":
    main()
