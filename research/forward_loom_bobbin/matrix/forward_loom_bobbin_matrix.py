"""Five raw Bobbin inputs interacting at a stationary Canal receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import TABLE, scan, send
from research.forward_loom_bobbin.stripe.forward_loom_bobbin_stripe import dates, domain as stripe_domain
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET, SAFE
from research.watch_head_canal.poll.watch_head_canal_poll import LEFT, RIGHT

GROUP = 533
HEADER = "".join(TABLE)
STEPS = (0, 2, 249, 2, 223, 2, 171, 2, 375, 310, 300, 310, 429, 310, 326, 310,
         274, 15, 209, 15, 352, 15, 209, 15, 181, 209, 181, 170, 181, 209, 181, 170)
STATIONS = (0, 13, 13, 13, 13, 13, 13, 13, 11, 11, 12, 11, 11, 11, 12, 11,
            12, 13, 12, 13, 12, 13, 12, 13, 12, 12, 12, 12, 12, 12, 12, 12)
OFFSETS = (539, 553, 573, 528, 541)


def pos(j):
    return GROUP*(j//5)+OFFSETS[j % 5]


def sentinel(n):
    return 5*(n//5+1)+3


def encode(w):
    """Write every bit literally on the same stock, without scanning for a high."""
    n = len(binary(w))
    roof = GROUP*(n//5+3)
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
    if q < 3 or "".join(str(row[d+j]) for j in range(21)) != HEADER:
        raise ValueError("invalid header")
    n = 5*(q-3)+r
    return "".join(str(row[pos(j)]) for j in range(n)), d


def domain(w):
    """Promise in the Lean stationary equivalence theorem."""
    if stripe_domain(w):
        return True
    tail = w[5*(w.index("1")//5+1):]
    return (len(tail) % 5 == 4 and tail.count("1") % 5 == 0 and
            all(i % 5 == 3 for i, b in enumerate(tail) if b == "1"))


def gate(m):
    """Predicate tested by Rule 30. Used only to validate the observed run."""
    a, b, c, d, e = (bool(m >> i & 1) for i in range(5))
    return m == 0 or d and (not a if e else a or not (b or c))


def classify(w, generations=20, cap=100_000):
    """Independent FIFO check. Return None if neither criterion fires within budget."""
    s = scan(0, w)
    seen = set()
    for _ in range(generations+1):
        if not s.ones:
            return True
        if s in seen or (s.write == 4 and 3 not in s.ones):
            return False
        if len(s.ones) > cap:
            return None
        seen.add(s)
        s = send(*s)
    return None


@dataclass(frozen=True)
class Reading:
    backend: str
    first_group: int | None
    mask: int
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
    group = nearest//5
    m = 8 if j < 0 else int(w[group*5:group*5+5][::-1], 2)
    steps = STEPS[m]
    distance = 13*group+STATIONS[m]
    d = 41*distance
    hit = gate(m)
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
    return Reading(engine, None if j < 0 else group, m, d, steps, distance if hit else 0,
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
