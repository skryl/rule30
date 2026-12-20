"""Literal period-five Rule 30 replay for TrackSpoolOrbit and TrackSpoolPair.

The scheduled observer knows only the turn, phase type, and initial
anchor. The tag interpreter is used separately to check its output.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.track.spool.track_spool import X, epoch

ANCHOR = 252
X_HEAD = {0: -211, 8: 2, 9: -2, 16: -52, 25: -80}
X_NEXT = {0: -446, 9: -376, 16: -402, 25: -431}
Y_HEAD = {2: -361, 14: -336, 23: -127, 30: -177, 39: -201}
Y_NEXT = {2: -531, 14: -568, 23: -497, 30: -527, 39: -548}
X_BANK = (0, 6, 11, 16, 21, 26, 31, 36, 41, 45, 51, 56, 61, 66, 71, 76)
Y_BANK = (1, 6, 14, 16, 21, 26, 31, 36, 41, 46, 51, 56, 61, 66, 74, 76,
          81, 86, 91, 96, 101, 106, 111, 119, 121, 126, 131, 136, 141, 146,
          154, 156, 161, 166, 171, 176, 181, 186, 191, 199, 201, 206, 211,
          216, 221, 226, 231, 236)
ACTIVE = (23, 30, 39, 14)


@dataclass(frozen=True)
class Row:
    """A packed interval. Each update discards its two outside cells."""
    low: int
    size: int
    bits: int

    def __getitem__(self, i):
        if not self.low <= i < self.low + self.size:
            raise IndexError(f"Site {i} outside the exact Rule 30 cone.")
        return (self.bits >> (i - self.low)) & 1

    def set(self, i, bit):
        return Row(self.low, self.size, self.bits ^ ((self[i] ^ bit) << (i - self.low)))

    def run(self, ticks):
        if not 0 <= 2 * ticks < self.size:
            raise ValueError("Cone too short.")
        data = self.bits
        for _ in range(ticks):
            data ^= (data >> 1) | (data >> 2)
        width = self.size - 2 * ticks
        return Row(self.low + ticks, width, data & ((1 << width) - 1))

    def alarm(self):
        return all(self[i] == 0 for i in (-2, -1, 0))


def initial(program, turns=2, anchor=ANCHOR):
    if program not in ("01", "00", "0"):
        raise ValueError("Choose 01, 00, or 0.")
    margin = 1000 + 375 * turns
    low = min(anchor, 0) - margin
    end = max(anchor, 0) + margin + 250 * (turns + (1 << turns)) + 1200
    size = end - low
    phase = sum((int((anchor - low - i) % 5 < 3) << i) for i in range(5))
    packed = phase * (((1 << (5 * ((size + 4) // 5))) - 1) // 31)
    row = Row(low, size, packed & ((1 << size) - 1))
    return row.set(anchor - 2, int(program == "01")).set(anchor + 2, int(program == "00"))


def slots(taps, base, sizes):
    i = 0
    for length in sizes:
        yield tuple(taps.get(k, base + 5 * k) for k in range(i, i + length))
        i += length


def positions(k, y):
    """Return variable-width sections and fixed stock slots as signed offsets."""
    pairs = 1 << k
    if y:
        selected = list(slots(Y_HEAD, 301, (12, 12, 24)))
        if pairs >= 2:
            selected.extend(slots(Y_NEXT, 601, (12, 12, 24)))
        return 299, selected, [850 + 250 * i + r for i in range(pairs - 2) for r in Y_BANK]
    selected = list(slots(X_HEAD, 301, (8,) * min(4, 2 * pairs)))
    if pairs >= 4:
        selected.extend(slots(X_NEXT, 601, (8,) * 4))
    return -215, selected, [1100 + 250 * i + r for i in range(pairs - 4) for r in X_BANK]


def observe(row, k, y, anchor=ANCHOR, *, taps=None):
    cursor, optional, stock = positions(k, y)
    j = anchor + 250 * k + 367 * y

    def bit(p):
        return row[j + (taps.get(p, p) if taps else p)]

    def extract(offsets):
        return "".join(str(bit(p)) for p in offsets)

    words = [extract(s) for s in optional]
    return "".join(w for w in words if "1" in w) + extract(stock), bit(cursor) * 4


def tick(k, y):
    return 375 * k + 367 * y


def trace(program, turns=4, anchor=ANCHOR):
    """Compare every complete scheduled configuration up to exhaustion or turns."""
    row = initial(program, turns, anchor)
    expected = "".join(X[int(b)] for b in program), 4
    previous = 0
    for e in range(2 * turns + 1):
        k, y = divmod(e, 2)
        now = tick(k, y)
        row = row.run(now - previous)
        actual = observe(row, k, y, anchor)
        if actual != expected:
            raise AssertionError((program, e, now, actual, expected))
        yield now, actual
        if not expected[0]:
            return
        expected = epoch(*expected)
        previous = now


def replace(row, j, first, second):
    """Four physical Y assignments in each of the first two pairs."""
    for marks, mask in ((Y_HEAD, first), (Y_NEXT, second)):
        for b, i in enumerate(ACTIVE):
            row = row.set(j + marks[i], (mask >> b) & 1)
    return row


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=4, choices=range(2, 11))
    args = parser.parse_args()
    for program in ("01", "00", "0"):
        print(f"X({program})")
        for now, (tape, phase) in trace(program, args.turns):
            print(f"  tick {now:4}   phase {phase}   {len(tape):5} tape bits")
        row = initial(program)
        for t in range(751):
            if row.alarm():
                print(f"  first stationary 000 at tick {t}")
                break
            row = row.run(1)
        else:
            print("  no stationary 000 through tick 750")


if __name__ == "__main__":
    main()
