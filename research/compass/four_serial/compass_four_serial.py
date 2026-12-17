"""Serial access and recurring three-cell gates on a single Rule 30 orbit."""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.four.compass_four import WIDTH
from research.compass.four_signed.compass_four_signed import BASE, MARKER
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


def screen_patterns():
    """The ten legal ten-cell rails, in order of increasing physical site."""
    left, right = 511, 341
    columns = []
    for _ in range(10):
        columns.append(left)
        left, right = ((left >> 1) | ((left & 1) << 9)) ^ (left | right), left
    return tuple("".join(str(c >> t & 1) for c in reversed(columns)) for t in range(10))


RAILS = screen_patterns()


def screen(cells):
    """Return True for a report. Input consists of physical sites −10 through 8."""
    if len(cells) != 19 or not set(cells) <= {"0", "1"}:
        raise ValueError("expected nineteen binary cells")
    rail = cells[:10]
    return rail not in RAILS or (cells[10:] == MARKER and rail != RAILS[0])


def interval(i):
    return 8192 << i


def advance(word, ticks):
    """Exact right-moving window with a blank right exterior."""
    for _ in range(ticks):
        word ^= (word >> 1) | (word >> 2)
    return word


def fixed_samples(word, depth, delays):
    """Independently compute the samples that a fixed physical site will see."""
    t = 0
    values = []
    for delay in delays:
        word = advance(word, delay-t)
        t = delay
        values.append(str(word >> (depth-delay) & 1))
    return "".join(values)


@dataclass(frozen=True)
class Gate:
    select: str
    pair: str
    inverted: bool

    def apply(self, old, samples):
        """Use just two control bits and the previous three raw cells."""
        flip_b = samples[0] == self.select
        flip_c = (samples[:2] == self.pair) ^ self.inverted
        return "".join(str(int(c) ^ b) for c, b in zip(old, (True, flip_b, flip_c)))


@dataclass(frozen=True)
class Record:
    address: int
    delays: tuple
    depth: int
    groups: tuple
    raw: tuple
    serial: tuple

    @property
    def width(self):
        return len(self.delays)

    @property
    def duration(self):
        return 5*interval(self.address)

    def compile(self, data, *, serial=False):
        """Read in order. There is no search for a favorable launch time."""
        if not 1 <= len(data) <= self.width or not set(data) <= {"0", "1"}:
            raise ValueError("expected a nonempty binary prefix within the record")
        columns = self.serial if serial else self.raw
        phase = 0
        for k, bit in enumerate(data):
            if columns[phase][k] != bit:
                phase += 1 << k
        return phase

    def load(self, data, *, serial=False):
        """Original period outside the loaded record. No timing edits."""
        if len(data) != self.width:
            raise ValueError("expected one bit per address")
        phase = self.compile(data, serial=serial)
        width = WIDTH + self.depth
        patch = f"{self.groups[phase]:0{width}b}"[::-1]
        # Keep the reference tail in its absolute phase.
        offset = self.depth % len(BASE.left)
        return Row(patch, -self.depth, left=BASE.left[offset:] + BASE.left[:offset])

    def unpack(self, samples):
        return self.raw[self.compile(samples, serial=True)][:len(samples)]

    def gate(self, *, serial=False):
        """Polarity choices from the first few phases of the reference record."""
        if self.width < 3:
            raise ValueError("need three addresses for a gate")
        def toggle(n, j):
            return self.raw[n][j] != self.raw[(n+5) % len(self.raw)][j]
        first = 0 if toggle(0, 1) else 1
        table = [toggle(n, 2) for n in range(4)]
        if sum(table) not in (1, 3):
            raise AssertionError("unexpected toggle parity")
        inverted = sum(table) == 3
        slot = table.index(not inverted)
        columns = self.serial if serial else self.raw
        return Gate(columns[first][0], columns[slot][:2], inverted)


@lru_cache(maxsize=8)
def calibrate(address=0, width=3):
    """The next address cuts off all influence from the arbitrary suffix."""
    if address < 0 or width < 1:
        raise ValueError("expected a nonnegative address and positive width")
    depth = max(24, 2*(address+width))
    while True:
        word = start = int(cone(BASE, -depth, WIDTH)[::-1], 2)
        distances = []
        groups = [word]
        for _ in range(1 << width):
            word = advance(word, interval(address))
            groups.append(word)
        for j in range(width+1):
            changed = groups[1 << j] ^ start
            if not changed:
                break
            distances.append(depth+1-changed.bit_length())
        if len(distances) == width+1:
            break
        depth *= 2
    reach = distances[-1]-1
    delays = tuple(distances[:-1])
    if not all(0 < a < b for a, b in zip(distances, distances[1:])):
        raise AssertionError("addresses out of order")
    fields = tuple(word >> (depth-reach) for word in groups[:-1])
    raw = tuple("".join(str(word >> (reach-j) & 1) for j in delays) for word in fields)
    serial = tuple(fixed_samples(word, reach, delays) for word in fields)
    if len(set(raw)) != len(fields) or len(set(serial)) != len(fields):
        raise AssertionError("collision in calibrated record")
    return Record(address, delays, reach, fields, raw, serial)


def replay(record, row, rounds=8, backend="auto"):
    """One autonomous run. Collect every sample directly from the native orbit."""
    if rounds < 0:
        raise ValueError("round count must be nonnegative")
    windows = []
    for m in range(rounds+1):
        tick = record.duration*m
        windows.append((tick, tick-record.depth, record.depth, m, -1))
        windows.extend((tick+d, tick, 1, m, j) for j, d in enumerate(record.delays))
    windows.sort()
    _, outputs = sample(row, [w[:3] for w in windows], backend)
    cells = {(m, j): value for (*_, m, j), value in zip(windows, outputs)}
    records = []
    for m in range(rounds+1):
        raw = "".join(cells[m, -1][-d] for d in record.delays)
        serial = "".join(cells[m, j] for j in range(record.width))
        if record.unpack(serial) != raw:
            raise AssertionError((m, raw, serial))
        if m and record.width >= 3:
            _, prior, samples = records[-1]
            if (record.gate(serial=True).apply(prior, samples) != raw[:3] or
                    record.gate().apply(prior, prior) != raw[:3]):
                raise AssertionError((m, prior, samples, raw))
        records.append((record.duration*m, raw, serial))
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="01001")
    parser.add_argument("--address", type=int, default=0)
    parser.add_argument("--serial", action="store_true", help="set the first serial samples")
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    record = calibrate(args.address, len(args.data))
    row = record.load(args.data, serial=args.serial)
    print("Stationary sample delays", record.delays)
    if record.width >= 3:
        print("Serial controls", record.gate(serial=True))
        print("Parallel controls", record.gate())
    print("    tick     raw  samples")
    for tick, raw, samples in replay(record, row, args.rounds, args.backend):
        print(f"{tick:8d}   {raw}  {samples}")
