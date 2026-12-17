"""Read an XOR and its later register decision on an exact Rule 30 cone."""
import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product

from research.general.lamp_fifth.lamp_fifth import advance
from research.general.lamp_loop.lamp_loop import date, require
from research.general.lamp_miss.lamp_miss import check
from research.general.lamp_relay import lamp_relay as relay
from research.general.orbits import orbits
from research.general.rule30.rule30 import Row
from research.quick.activity.quick_activity import seed


PHASE = {"001": 1, "010": 3, "100": 5}
MASK = {1: (0, 0x4647), 3: (0x222A, 0xA8A8), 5: (0x4444, 0x5757)}
SETTINGS = tuple(product((0, 1), repeat=3))


def opening(row):
    """Six fixed taps on a sample of sites -17 to 9."""
    return PHASE.get(row[11:14]) if row[19:22] == "000" else None


def slot(x):
    """From the pass boundary. The low bit of x is site 1."""
    return 1 if x & 4 and x & 24 else 5 if x & 28 else 3


def predict(phase, address, b, c):
    return c & (MASK[phase][b] >> address)


def exhaustive():
    """The schedule on all legal prefixes, then every local comparison."""
    count = Counter()
    for x in range(8192):
        if x % 8 not in (0, 3, 7):
            continue
        y = advance(x)
        low = int(y & 31 == 19)
        dates = [t for t in MASK if not advance(x, 0, t) & 14]
        require(len(dates) <= 1, x, "two openings")
        if low or x & 1 and x & 31 != 19:
            require(dates == [slot(x)], x, "wrong date")
        for t in dates:
            u = advance(x, 0, t)
            a, b = u & 1, u >> 4 & 1
            require(a != (advance(x, 0, t-1) & 1) == (x & 1), x, "no change")
            require(predict(t, u >> 5 & 15, b, a ^ b) == low, x, "alarm")
            count[t, low] += 1
    for t, east, (a, b, c) in product(MASK, range(128), SETTINGS):
        u = (east << 5) | a | (b << 4)
        middle = advance(u, t, t+1)
        joint = advance(middle, t+1, t+2)
        require(middle & 14 == 2*a + 8*b and joint >> 2 & 1 == a ^ b, u, "XOR")
        altered = joint & ~4 | c << 2
        gate = advance(altered, t+2, 7)
        v = advance(gate, 7)
        require(gate & 3 == 2 and v & 3 == 3, u, "lost high gate")
        require((v & 31 == 19) == predict(t, east & 15, b, c), u, "comparison")
    return count


@dataclass(frozen=True)
class Write:
    start: int
    phase: int
    a: int
    b: int
    address: int
    low: int

    @property
    def tick(self):
        return self.start + self.phase

    @property
    def literal(self):
        return self.start + 8

    @property
    def control(self):
        return self.phase, self.b, self.address


def sample(row, start, length, backend, flips=()):
    windows = ((t, -17, 27) for t in range(start, start+length))
    rows = orbits.sample(row, windows, backend, flips=flips)[1]
    for tick, j in flips:
        z = rows[tick-start]
        rows[tick-start] = z[:17+j] + str(1-int(z[17+j])) + z[18+j:]
    return rows


def hit(row):
    return row.startswith(relay.LITERAL)


def verify(rows, t, c):
    """Check separate physical sites and observable instruction timing."""
    r = rows[t]
    require(opening(r) == t, t, "missing opening")
    a, b = int(r[18]), int(r[22])
    address = int(r[23:27][::-1], 2)
    require(rows[t+1][19:22] == f"{a}0{b}", t, "inputs")
    require(int(rows[t+2][20]) == c, t, "meeting site")
    low = predict(t, address, b, c)
    require(hit(rows[8]) == low, t, "literal")
    local = [z[11:] for z in rows]
    check(local, 0, low)
    date(local, 9, 8+8*low)
    return a, b, address, low


def replay(row, rounds, backend="auto", start=0):
    """Unmodified pass boundaries from start through start+8*(rounds-1)."""
    if rounds < 1:
        raise ValueError("expected at least one round")
    turns, pairs = [], []
    rows = sample(row, start, 8*rounds+18, backend)
    for k in range(0, 8*rounds, 8):
        x = int(rows[k][18:][::-1], 2)
        dates = [j for j in range(8) if opening(rows[k+j]) is not None]
        require(len(dates) <= 1, k, "opening repeated")
        if hit(rows[k+8]) or x & 1 and x & 31 != 19:
            require(dates == [slot(x)], k, "schedule")
        if not dates:
            continue
        t, = dates
        z = rows[k+t]
        require(rows[k+t-1][18] == rows[k][18] != z[18], k, "changed first input")
        result = verify(rows[k:k+26], t, int(z[18]) ^ int(z[22]))
        w = Write(start+k, t, *result)
        if turns:
            p = turns[-1]
            if (p.start+8 == w.start and not p.low and w.low and p.a == w.a == 0):
                require(p.control != w.control, k, "unchanged control")
                pairs.append(k//8-1)
        turns.append(w)
    # A pair needs two complete sampled passes. Its first pass is at
    # most 175 passes from any chosen boundary.
    edges = [-1, *pairs, rounds-1]
    require(all(y-x <= 176 for x, y in zip(edges, edges[1:])), start, "pair gap")
    return turns, pairs


def compare(row, event, backend="auto"):
    """Eight diagnostic copies. The ordinary path uses no substitutions."""
    answers = []
    for a, b, c in SETTINGS:
        changes = [(event.tick, i) for i, f in ((1, a ^ event.a), (5, b ^ event.b)) if f]
        if c != a ^ b:
            changes.append((event.tick+2, 3))
        rows = sample(row, event.start, 26, backend, changes)
        f, g, address, low = verify(rows, event.phase, c)
        require((f, g, address) == (a, b, event.address), event.tick, "comparison inputs")
        answers.append(low)
    return tuple(answers)


def remote(n, gate, a, b, suffix, rounds, backend="auto"):
    """Sample the fixed literal from tick zero, including the long approach."""
    if rounds < 1:
        raise ValueError("expected at least one round")
    start = 4263+70*n
    limit = start+8*rounds
    z, zero, station = relay.seed(n, gate, a, b, suffix, limit+40)
    row = Row(f"{z:b}"[::-1], -zero-station)
    hits = [i for i, r in enumerate(sample(row, 0, limit+1, backend)) if hit(r)]
    if not (gate >> (a+2*b) & 1):
        require(not hits, start, "false input")
        return row, (), ()
    turns, pairs = replay(row, rounds, backend, start)
    require(hits == [w.literal for w in turns if w.low], start, "hit provenance")
    return row, turns, pairs


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--word", type=lambda x: int(x, 0), default=3)
    ap.add_argument("--rounds", type=int, default=16)
    ap.add_argument("--remote", nargs=4, type=int, metavar=("N", "G", "A", "B"))
    ap.add_argument("--exhaustive", action="store_true")
    args = ap.parse_args()
    if args.exhaustive:
        print("Prefixes per (phase, low)", dict(sorted(exhaustive().items())))
    if args.remote:
        initial, events, starts = remote(*args.remote, 1, args.rounds)
    else:
        initial = seed(args.word)
        events, starts = replay(initial, args.rounds)
    print("Open  A  B  XOR  Literal  Low  Gate  Next")
    for w in events:
        print(f"{w.tick:4}  {w.a}  {w.b}   {w.a ^ w.b}  {w.literal:7}  {w.low:3}  "
              f"{w.start+15:4}  {w.start+17+8*w.low:4}")
    print("Consecutive high and low decisions at pass indices", starts)
    first = next((w for w in events if w.low), None)
    if first:
        print("First low, eight replacements in 000 through 111 order", compare(initial, first))
