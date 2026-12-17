"""All-input detector for one nonregular marked program on Bell.

Three one-way cursors move along the same blank records. The front
cursor always leads, so the simulator can compute the transducer once
and share its stream through iterator copies in race(). No count, input,
clock number or program reaches the finite control at run time.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import pairwise

from research.compass.ring import compass_ring as ring
from research.compass_bell.overview.compass_bell import Target, encode_program, launch
from research.compass_queue.half.compass_queue_half import PROGRAM, Spot, race
from research.general.rule30.rule30 import words
from research.watch_head.pilot.watch_head_pilot import DISPLAY


TARGET = Target(PROGRAM, 2)

# Pairs of next-mode and token flag. Column A appends 01, B appends 1000.
FEED = {
    "fresh":  (("single", True), ("runB", True)),
    "single": (("evenA", False), ("oddB", True)),
    "oddA":   (("evenA", False), ("oddB", True)),
    "evenA":  (("oddA", True), ("evenB", True)),
    "oddB":   (("bad", False), ("oddB", True)),
    "evenB":  (("bad", False), ("evenB", True)),
    "runB":   (("tailA", True), ("runB", True)),
    "tailA":  (("tailA", True), ("bad", False)),
    "bad":    (("bad", False), ("bad", False)),
}
ALLOW = {
    0: {"fresh", "single", "evenA", "evenB", "runB", "tailA"},
    2: {"fresh", "single", "oddA", "oddB"},
}


@dataclass(frozen=True)
class Record:
    time: int
    hue: int
    bit: bool | None
    gate: bool


def letters(records):
    """The timestamp is a cursor position. Only the hues select a pair."""
    for a, b in pairwise(records):
        if (b.hue-a.hue) % 13 in (1, 12):
            yield b.time, a.bit, a.gate
            if a.bit is None:
                return


@dataclass
class Scan:
    phase: int = 0
    mode: str = "fresh"
    flag: bool = False

    def tokens(self, records):
        for t, bit, gate in letters(records):
            if bit is None:
                yield Spot(t, False)
                return
            self.flag |= gate
            token = False
            if bit and self.phase in (0, 3):
                self.mode, token = FEED[self.mode][self.phase == 3]
            self.phase = (self.phase+1) % 4
            if token:
                yield Spot(t, True)
        raise ValueError("records ended without a terminal")

    def result(self, chase):
        if self.flag:
            return True
        if self.phase in ALLOW:
            return self.mode not in ALLOW[self.phase] or chase
        return self.mode not in ("fresh", "runB")


def alarm(records):
    scan = Scan()
    chase = race(scan.tokens(records))
    return scan.result(chase)


def source(word):
    """Compare with direct tag execution to a mark, empty tape or exact cycle."""
    seen, phase = set(), 0
    while word and (phase, word) not in seen:
        if phase == 2 and word.startswith("1"):
            return len(seen)
        seen.add((phase, word))
        phase, word = list(PROGRAM.states(word, 1, phase))[1]
    return None


def sample(bits, width):
    """The last field is ray 9 one ordinary tick later."""
    hue = DISPLAY.index(bits >> (width+7) & 31)
    bit = None if bits >> (width+2) & 1 else bool(bits >> (width+15) & 1)
    gate = bool(ring.move(bits, width, 1) >> (width+9) & 1)
    return hue, bit, gate


@lru_cache(maxsize=13)
def screen(residue):
    """The upper strip cycles in 26 ticks independently of the lower rows."""
    bits = ring.move(ring.raw(ring.BASE, 0), 0, (32*residue+1) % 26)
    return sample(bits, 0)


def arithmetic(p, z, word):
    """Independent arithmetic source of records from the launch clock."""
    s = launch(p, z, 0, word)
    r = s
    while True:
        yield Record(r-s, *screen(r % 13))
        r += r & -r


def physical(bits, width, origin, samples):
    """Measure every blank run and record display on the unedited strip."""
    mask = (1 << (width-2))-1
    t, best = 0, -1
    while True:
        lower = bits & mask
        if not lower:
            raise ValueError("replay strip too narrow")
        blanks = width-2-lower.bit_length()
        tick = origin+ring.P*t
        samples[tick, -3-blanks, blanks+1] = "1"+"0"*blanks
        if blanks > best:
            best = blanks
            record = Record(t, *sample(bits, width))
            samples[tick, 2, 14] = f"{bits >> (width+2) & 16383:014b}"[::-1]
            samples[tick+1, 9, 1] = str(int(record.gate))
            yield record
        t += 1
        bits = ring.move(bits, width, ring.P)


def replay(word, backend="auto", width=96):
    """Use the proved zero-payload specialization for affordable raw replay."""
    if width < 3:
        raise ValueError("need at least three lower rays")
    origin = ring.P*launch(TARGET, 0, 0, word)+1
    bits = ring.move(ring.raw(ring.BASE, width), width, origin)
    samples, seen = {}, []
    expected = arithmetic(TARGET, 0, word)

    def compare():
        for record in physical(bits, width, origin, samples):
            want = next(expected)
            if record != want:
                raise AssertionError((record, want))
            seen.append(record)
            yield record

    result = alarm(compare())
    if result != (source(word) is not None):
        raise AssertionError((result, word))
    name = ring.verify(ring.BASE, samples, width, backend)
    return name, result, seen


def check(bound):
    z = encode_program(TARGET)
    total = marked = 0
    for word in words(bound):
        signal = alarm(arithmetic(TARGET, z, word))
        if signal != (source(word) is not None):
            raise AssertionError((word, signal))
        total += 1
        marked += signal
    return total, marked


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=9)
    parser.add_argument("--replay")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    count, signals = check(args.bound)
    print(f"{signals} marked out of {count} inputs")
    if args.replay is not None:
        device, verdict, seen = replay(args.replay, args.backend)
        print(device, "signal", verdict, "source mark", source(args.replay))
        for item in seen:
            print(item)
