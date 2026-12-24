"""A stored answer reappears at the next reset and controls a two-tick gate."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def seed(a, b):
    if (a, b) not in ((0, 0), (0, 1), (1, 0), (1, 1)):
        raise ValueError("expected two controller bits")
    return f"11000000{b}1000000{a}1000000110010110011111"


def move(x, steps):
    """Calculate timing and polarity from the controller's eastern part alone."""
    for _ in range(steps):
        x ^= (x >> 1) | (x >> 2)
    return x


@dataclass(frozen=True)
class Address:
    period: int
    depth: int
    delay: int
    mask: int
    polarity: int

    @property
    def rounds(self):
        return (self.depth-2)//4


@lru_cache(maxsize=32)
def locate(a, b, rank):
    if rank < 0:
        raise ValueError("expected nonnegative rank")
    p = 8192 << rank
    source = int(seed(a, b)[::-1], 2)
    width = 64
    while True:
        field = move(source << width, p)
        record = field & ((1 << width)-1)
        if record:
            break
        width *= 2
    d = width-record.bit_length()+1
    if not rank < d <= 2*p-4:
        raise AssertionError(("depth", rank, d))
    # A two-bit truth table for the moving boundary with the target low.
    # This calculation selects observations. The native replay below starts
    # each input at time zero and never writes to a running trajectory.
    head = field >> (width-d)
    at = [move((head << 2) | (u << 1), p) for u in (0, 1)]
    if any(x & 4 for x in at):
        raise AssertionError("marker still high at reset")
    delay = int(at[0] % 2 == at[1] % 2)
    first, other = (move(x, delay) for x in at)
    if (first ^ other) & 3 != 3:
        raise AssertionError("payload and answer did not both return")
    return Address(p, d, delay, first >> 1 & 1, first & 1)


def replay(a, b, rank, pins=(0, 0, 0, 0), visits=(0, 1), backend="auto"):
    """Verify a single unbroken run, in physical coordinates."""
    if len(pins) != 4 or any(v not in (0, 1) for v in pins):
        raise ValueError("expected four binary pins")
    if not visits or any(i < 0 for i in visits) or sorted(set(visits)) != list(visits):
        raise ValueError("expected a strictly increasing list of visits")
    place = locate(a, b, rank)
    p, d = place.period, place.depth
    word = "".join(map(str, reversed(pins)))+"0"*d+seed(a, b)
    row = Row(word, -26-d-4)
    lag = (d+1)//2
    slots = {}
    for visit in visits:
        s = p*(2*visit+1)
        start = s+p+place.delay
        if not s+lag+1 < s+p <= start < s+2*p:
            raise AssertionError("invalid chronology")
        for t in (*range(s, s+lag+2), *range(start, start+2*place.rounds+1)):
            slots[t] = (t, t-26-d-4, 6)
    engine, raw = sample(row, slots.values(), backend)
    states = {t: tuple(map(int, value[::-1])) for t, value in zip(slots, raw, strict=True)}
    reports = {}
    for visit in visits:
        s = p*(2*visit+1)
        start = s+p+place.delay
        _, _, u, x, _, _ = states[s]
        if any(not states[s+i][1] for i in range(lag)) or states[s+lag][1]:
            raise AssertionError(("marker", visit))
        answer = states[s+lag+1][3]
        if answer != u ^ x:
            raise AssertionError(("first write", visit))
        enable, drive, y, z = states[start][2:]
        if (enable, drive) != (u ^ place.mask, answer ^ place.polarity):
            raise AssertionError(("missing answer", visit, place))
        reports[visit] = (enable, drive, y, z)
        if visit-16 in reports and reports[visit] != reports[visit-16]:
            raise AssertionError(("32 epochs", visit))
        for i in range(place.rounds):
            time = start+2*i
            if states[time] != (0, 0, enable, drive, y, z):
                raise AssertionError(("lost input", time, states[time]))
            mid = (enable, drive ^ enable, y ^ (drive | enable), z ^ (y | drive))
            if states[time+1] != (0, 0, *mid):
                raise AssertionError(("first tick", time, states[time+1]))
            z ^= enable & int(drive == y)
            if states[time+2][2:] != (enable, drive, y, z):
                raise AssertionError(("second tick", time, states[time+2]))
    return engine, tuple(reports.values())


def check(a, b, rank, visits=(0, 1), backend="auto"):
    book = []
    for pins in product((0, 1), repeat=4):
        name, reports = replay(a, b, rank, pins, visits, backend)
        book.append(reports)
    for group in zip(*book, strict=True):
        if len(set(group)) != 16:
            raise AssertionError("incomplete input table")
    return name, locate(a, b, rank), book[0]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also replay after 32 epochs")
    args = parser.parse_args()
    for a, b, top in [(0, 0, 5), (0, 1, 4), (1, 0, 3), (1, 1, 3)]:
        for rank in range(top+1):
            visits = (0, 1, 16, 17) if args.full and rank <= 2 else (0, 1)
            print(a, b, rank, check(a, b, rank, visits), flush=True)
