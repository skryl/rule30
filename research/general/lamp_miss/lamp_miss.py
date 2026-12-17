"""A fixed enable test and the changing command that it accepts."""
import argparse
from dataclasses import dataclass

from research.general.lamp_fifth import lamp_fifth as fifth


# The letters are physical sites -6, -5, -4 in that order.
PHASE = {"001": 1, "010": 3, "111": 4, "100": 5}
SLOTS = tuple(PHASE.values())


def available(t, x):
    """Compile a table entry with both values of site five, bit 4."""
    for b in (0, 1):
        gate = fifth.advance((x & ~16) | b << 4, t, 7)
        if gate & 3 != 2 or (fifth.advance(gate, 7) & 31 == 19) != b:
            return False
    return True


TABLE = {
    t: frozenset(x for x in range(1 << 12) if not x & 16 and available(t, x))
    for t in SLOTS
}


def socket(row):
    """Only fourteen cells of one row. Site 5, at index 11, is absent."""
    t = PHASE.get(row[:3])
    if t is not None:
        index = int((row[7:11] + "0" + row[12:19])[::-1], 2)
        if index in TABLE[t]:
            return t
    return None


def edges(x, bit):
    """Phases on one round with a decisive edge and the requested new bit."""
    for t in SLOTS:
        old = fifth.advance(x, 0, t-1)
        new = fifth.advance(old, t-1, t)
        if ((old ^ new) & 16 and new >> 4 & 1 == bit and available(t, new)):
            yield t


def exhaustive():
    """Check every admissible round prefix, without any rank data."""
    counts = [0, 0]
    for x in range(1 << 13):
        if x % 8 not in (0, 3, 7):
            continue
        y = fifth.advance(x)
        for b in (0, 1):
            dates = tuple(edges(x, b))
            if b:
                fifth.require(bool(dates) == (y & 31 == 19), x, "rising edge")
            if dates:
                counts[b] += 1
                fifth.require(y & 3 == 3 and (y & 31 == 19) == b, x, "actual decision")
            for t in dates:
                altered = fifth.advance(x, 0, t) ^ 16
                before = fifth.advance(altered, t, 7)
                result = fifth.advance(before, 7)
                fifth.require(before & 3 == 2 and result & 3 == 3, x, "altered gate")
                fifth.require((result & 31 == 19) != b, x, "altered decision")
    return tuple(counts)


@dataclass(frozen=True)
class Reading:
    tick: int
    phase: int
    previous: int
    value: int
    gate: int
    next_start: int

    @property
    def changed(self):
        return self.previous != self.value


def check(rows, start, value):
    """The high gate and pair agree. The later timing uses the command."""
    gate = start+15
    early = start+17
    next_start = start+(25 if value else 17)
    fifth.require(fifth.gate(rows[start+7]) == "001", gate, "intermediate gate")
    fifth.require(rows[start+8][7:9] == "11", gate, "intermediate pair")
    fifth.require(fifth.clocked(rows[start+9]), gate, "instruction")
    fifth.require(fifth.gate(rows[gate]) == ("000" if value else "001"), gate, "decision")
    fifth.require(rows[gate+1][7:9] == str(1-value)*2, gate, "register")
    fifth.require(fifth.clocked(rows[early]) != bool(value), gate, "short interval")
    fifth.require(fifth.clocked(rows[next_start]), gate, "next start")
    return next_start


def replay(word, through, backend="auto"):
    """Observe each ordinary tick. The observer has no input into the run."""
    if through < 0:
        raise ValueError("negative horizon")
    rows = fifth.observe(word, 0, through+26, backend)
    readings = []
    for tick, row in enumerate(rows[:through+1]):
        t = socket(row)
        if t is None:
            continue
        fifth.require(t == tick % 8, tick, "phase label")
        old, bit = int(rows[tick-1][11]), int(row[11])
        next_start = check(rows, tick-t, bit)
        readings.append(Reading(tick, t, old, bit, tick+15-t, next_start))
    predicted = {r.gate for r in readings if r.changed and r.value and r.gate <= through}
    observed = {i for i in range(15, through+1) if fifth.alarm(rows[i])}
    fifth.require(predicted == observed, through, "missed or extra low report")
    for b, span in ((0, 452), (1, 1212)):
        dates = [-1] + [r.tick for r in readings if r.changed and r.value == b] + [through+1]
        fifth.require(all(v-u <= span for u, v in zip(dates, dates[1:])), through,
                      "overlong gap")
    return readings


def comparison(word, reading, backend="auto"):
    """Reverse only site 5 at a genuine opportunity on a separate copy."""
    t = reading.phase
    start = reading.tick-t
    real = fifth.observe(word, start, 26, backend)
    other = fifth.trial(word, start, 26, (t,), backend)
    fifth.require(real[:t] == other[:t], start, "prior rows changed")
    for path, b in ((real, reading.value), (other, 1-reading.value)):
        fifth.require(socket(path[t]) == t and int(path[t][11]) == b, start, "socket")
        check(path, 0, b)
    for i in range(8):
        fifth.require(fifth.gate(real[i]) == fifth.gate(other[i])
                      and fifth.clocked(real[i]) == fifth.clocked(other[i]), i, "early signal")
    return start + (17 if reading.value else 25)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=lambda x: int(x, 0), default=3)
    parser.add_argument("--through", type=int, default=96)
    parser.add_argument("--all", action="store_true", help="also show unchanged commands")
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    if args.exhaustive:
        print("Prefixes with decisive edges, falling and rising", exhaustive())
    print("Write  Phase  Edge  Gate  Pattern  Next  Other")
    for r in replay(args.word, args.through):
        if args.all or r.changed:
            other = comparison(args.word, r)
            print(f"{r.tick:5}  {r.phase:5}    {r.previous}{r.value}  {r.gate:4}"
                  f"      00{1-r.value}  {r.next_start:4}  {other:5}")
