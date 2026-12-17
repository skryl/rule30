"""Repeated paired writes and recovery of earlier decisions from one snapshot."""
import argparse
from dataclasses import dataclass
from itertools import product

from research.general.lamp_loop.lamp_loop import date, require
from research.general.lamp_miss import lamp_miss as miss
from research.general.orbits import orbits
from research.quick.activity.quick_activity import seed


BLOCK = 560
MASK = 8191


def tick(x, t):
    return ((x << 1) | int(t % 8 != 7)) ^ (x | x >> 1)


def advance(x, start, stop):
    for t in range(start, stop):
        x = tick(x, t)
    return x


def ready(x):
    return x >= 0 and x & 7 in (0, 3, 7)


def test(v, t, first, second):
    """A flip at site 6, a tick, then a flip at site 7."""
    w = tick(v ^ (first << 5), t) ^ (second << 6)
    gate = advance(w, t+1, 7)
    y = tick(gate, 7)
    if gate & 1 or y & 3 != 3:
        return None
    return int(y & 31 == 19)


def indicator(x):
    """Table at a boundary, with bit 1 reconstructed from bit 0."""
    if not ready(x):
        raise ValueError("not a pass boundary")
    v = x
    for t in range(1, 6):
        old, v = v, tick(v, t-1)
        if old & 32 or v & 96 != 96:
            continue
        results = tuple(test(v, t, a, b) for a, b in product((0, 1), repeat=2))
        if results in ((1, 0, 0, 1), (0, 1, 1, 0)):
            return t, results[0]
    return None


TABLE = {x & ~2: indicator(x) for x in range(8192) if ready(x)}


def visible(row):
    """Physical sites -7..13. Site 2 and five clock cells are unused."""
    if len(row) != 21:
        raise ValueError("expected sites -7 through 13")
    if row[0] != "1" or row[2] != "0":
        return None
    word = int((row[8]+"0"+row[10:])[::-1], 2)
    return TABLE.get(word)


@dataclass(frozen=True)
class Turn:
    start: int
    phase: int
    alarm: int

    @property
    def arrival(self):
        return self.start+self.phase+1

    @property
    def gate(self):
        return self.start+15

    @property
    def address(self):
        return BLOCK+7-self.arrival


def first(word):
    """Take the first announcement after one full pass."""
    if not ready(word):
        raise ValueError("not a ready clock")
    x = word
    for t in range(8, 529, 8):
        x = advance(x, t-8, t)
        entry = TABLE[x & (MASK ^ 2)]
        if entry is not None:
            return Turn(t, *entry)
    raise ValueError("missing announcement")


def run_block(word, change=0):
    turn = first(word)
    x = advance(word, 0, turn.arrival)
    require(x & 64 == 0, turn.arrival, "missing falling edge")
    y = advance(x ^ (change << 6), turn.arrival, BLOCK)
    require(ready(y), BLOCK, "clock lost")
    return y


def east(x):
    return x ^ ((x >> 1) | (x >> 2))


def invert(y):
    """Compute the right-to-left inverse in parallel until stable."""
    x = y
    for _ in range(y.bit_length()+1):
        z = y ^ ((x >> 1) | (x >> 2))
        if x == z:
            return z
        x = z
    raise ValueError("inverse did not settle")


def restore(word, ticks):
    x = word >> ticks
    for _ in range(ticks):
        x = invert(x)
    return x


@dataclass(frozen=True)
class Reading:
    previous: int
    turn: Turn
    arrival_word: int
    alarm_word: int

    @property
    def switch(self):
        return self.arrival_word >> 6 & 1

    @property
    def low(self):
        return 1 ^ (self.alarm_word >> 1 & 1)


def read(word):
    """Only the final positive word is supplied."""
    previous = restore(word, BLOCK)
    turn = first(previous)
    incoming = restore(word, BLOCK-turn.arrival)
    gate = restore(word, BLOCK-turn.gate)
    result = Reading(previous, turn, incoming, gate)
    require(gate & 1 == 0, turn.gate, "absent gate")
    require(result.low == turn.alarm ^ result.switch, turn.gate, "recovered wrong alarm")
    return result


def history(word, count):
    records = []
    for _ in range(count):
        result = read(word)
        records.append(result)
        word = result.previous
    return tuple(reversed(records))


def distinguish(x, left, right):
    """Check the exact position of the leading difference after unequal settings."""
    if left == right or len(left) != len(right):
        raise ValueError("need equal-length different histories")
    a = b = x
    expected = None
    for i, (u, v) in enumerate(zip(left, right)):
        if expected is None and u != v:
            expected = first(a).address + BLOCK*(len(left)-1-i)
        a, b = run_block(a, u), run_block(b, v)
    require((a ^ b).bit_length() == expected, len(left), "wrong leading difference")
    return expected


def verify(rows, phase, alarm, a=0, b=0):
    """All ordinary ticks through the next instruction."""
    t = phase
    require(rows[t-1][12] == "0" and rows[t][12:14] == "11", t, "sending edge")
    require(int(rows[t+1][13]) == a, t+1, "receiving value before second flip")
    answer = alarm ^ a ^ b
    follow = miss.check(rows, 0, answer)
    date(rows, 9, follow-9)
    return answer, follow


def compare(x, backend="auto"):
    """Test both reversals independently on the first announced operation."""
    turn = first(x)
    s, t = turn.start, turn.phase
    trials = []
    for a, b in product((0, 1), repeat=2):
        flips = tuple((s+t+k, 6+k) for k, flag in enumerate((a, b)) if flag)
        rows = orbits.sample(seed(x), [(s+i, -6, 19) for i in range(26)],
                             backend, flips=flips)[1]
        trials.append(verify(rows, t, turn.alarm, a, b))
    return tuple(trials)


def replay(x, switches, backend="auto"):
    """One ordinary evolution including the actual western half-line."""
    if not switches or any(b not in (0, 1) for b in switches):
        raise ValueError("supply at least one binary setting")
    turns, flips = [], []
    width = max(2, x.bit_length())
    stop = BLOCK*len(switches)
    probes = [(t, -7, 21) for t in range(stop+1)]
    y = x
    for i, b in enumerate(switches):
        base = BLOCK*i
        turn = first(y)
        turns.append(turn)
        if b:
            flips.append((base+turn.arrival, 7))
        for k in (turn.arrival, turn.gate, BLOCK):
            probes.append((base+k, 1, width+base+k+1))
        y = run_block(y, b)
    probes.sort()
    samples = orbits.sample(seed(x), probes, backend, flips=flips)[1]
    values = dict(zip(probes, samples))

    def positive(t):
        return int(values[t, 1, width+t+1][::-1], 2)

    physical = [values[t, -7, 21] for t in range(stop+1)]
    terminal = positive(stop)
    require(terminal == y, stop, "packed clock disagrees with physical row")
    records = history(terminal, len(switches))
    for i, (entry, turn, b) in enumerate(zip(records, turns, switches)):
        u = BLOCK*i
        h = u+turn.start
        require(entry.previous == (positive(u) if u else x), u, "lost earlier input")
        require(entry.turn == turn and entry.switch == b, u, "wrong reconstructed choice")
        require(all(visible(row) is None for row in physical[u+8:h]), u, "earlier announcement")
        require(visible(physical[h]) == (turn.phase, turn.alarm), h, "wrong announcement")
        rows = [r[1:20] for r in physical[h:h+26]]
        verify(rows, turn.phase, turn.alarm, 0, b)
        require(entry.arrival_word == positive(u+turn.arrival) ^ (b << 6),
                u+turn.arrival, "recovered a different receiving row")
        require(entry.alarm_word == positive(u+turn.gate),
                u+turn.gate, "recovered a different alarm row")
        if not flips:
            for tick in range(u, u+BLOCK):
                result = visible(physical[tick])
                if result is not None and tick+25 <= stop:
                    require(tick % 8 == 0, tick, "announcement off the clock boundary")
                    verify([r[1:20] for r in physical[tick:tick+26]], *result)
    return terminal, records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=lambda s: int(s, 0), default=3)
    parser.add_argument("--switches", default="0000",
                        help="diagnostic bits, all zero for the unedited orbit")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    z, data = replay(args.word, tuple(map(int, args.switches)), args.backend)
    print(f"Recovered {len(data)} records from one {z.bit_length()}-bit positive word.")
    print("Block  Announcement  Arrival  Site 7  Gate tick  Gate  Next instruction")
    for i, entry in enumerate(data):
        turn = entry.turn
        u = BLOCK*i
        print(f"{i+1:5d}  {u+turn.start:12d}  {u+turn.arrival:7d}  {entry.switch:6d}"
              f"  {u+turn.gate:9d}  00{1-entry.low}   {u+turn.gate+2+8*entry.low:9d}")
    print("First announcement, four diagnostic gate and timing outcomes",
          compare(args.word, args.backend))
