"""Four in-flight readings and exact reconstruction along a two-site path."""
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import SITE, baseline
from research.tag_relay_apex.overview.tag_relay_apex_return import board
from research.track_chime.courier.track_chime_courier import prepare

STATION = 17036
HOP = 64360
OFFSETS = (0, HOP, HOP+1, 2*HOP)


def drifts(bits):
    a, b, c, d = map(int, bits)
    return c == a ^ (b | d)


def clashes():
    """Offsets with a violation independent of either station's state."""
    for i in range(STATION):
        slots = tuple((i+t) % STATION for t in OFFSETS)
        if max(slots) <= 14032 and 2115 not in slots:
            if not drifts(map(baseline, slots)):
                yield i


def replay(backend="auto"):
    """Compare two terminal states with a short three-hop flight.

    Time zero is an aligned station boundary or the masked send.
    Three hops suffice here because the witness starts at local tick 1.
    """
    checks = [(1+t, SITE, 1) for t in OFFSETS]
    for b in (0, 1):
        x = board(4 if b else 10, (4,)*8, backend=backend)
        _, values = sample(x, checks, backend)
        yield f"station {b}", "".join(values)
    stock = prepare(3, 0, backend)
    for u in (0, 1):
        for b in (0, 1):
            y = Row(stock+f"01{u}0{b}", 163-len(stock))
            _, values = sample(y, checks, backend)
            yield f"flight {u}{b}", "".join(values)


def reconstruct(path, pairs):
    """Recover an initial interval [path[-1]−n,path[0]+1] from adjacent reads.

    n = len(path)−1. The upper bound at the first tick is inclusive.
    Long eastward jumps can leave this interval empty.
    """
    if not path or len(pairs) != len(path):
        raise ValueError("one pair per tick")
    if any(b < a-1 for a, b in zip(path, path[1:])):
        raise ValueError("western step longer than one")
    known = {}
    start = path[-1]
    for t in reversed(range(len(path))):
        j = path[t]
        u, v = map(int, pairs[t])
        now = {j: u, j+1: v}
        if t+1 < len(path):
            for i in range(j, start-1, -1):
                now[i-1] = known[i] ^ (now[i] | now[i+1])
            start -= 1
        known = now
    return start, "".join(str(known[i]) for i in range(start, path[0]+2))


if __name__ == "__main__":
    offsets = tuple(clashes())
    print("station offsets", len(offsets), "first", offsets[0])
    print("largest gap", max(b-a-1 for a, b in
          zip(offsets, offsets[1:]+(STATION+offsets[0],))))
    for label, code in replay():
        print(label, code, "drifts", drifts(code))
