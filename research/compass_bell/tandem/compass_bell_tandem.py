"""Two forward readings of a single Bell orbit, with relative drift.

Both cursors advance on every strobe. The second takes one additional
strobe per token. The control never compares times or counts tokens.
It keeps two spatial record positions, for blanks and disagreements.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.ring import compass_ring as ring
from research.compass_bell.overview.compass_bell import launch
from research.compass_bell.half.compass_bell_half import Record, Scan, TARGET, sample, source


@dataclass
class Depth:
    best: int = -2
    missed: bool = False

    def update(self, ray):
        self.missed = self.best <= ray
        if not self.missed:
            self.best = ray


class Pair:
    """Independent strip copies advance to points of the same time line.

    The variables first and second are timestamps used for replay logging.
    All measured windows, including coincident ones, are checked against
    one unedited evolution from the common initial row.
    """

    def __init__(self, s, width):
        if width < 3 or s < 0:
            raise ValueError("invalid replay setup")
        self.width = width
        self.first = self.second = ring.P*s+1
        self.a = self.b = ring.move(ring.raw(ring.BASE, width), width, self.first)
        self.samples = {}
        self.checks = []

    def together(self):
        self.a = ring.move(self.a, self.width, ring.P)
        self.b = ring.move(self.b, self.width, ring.P)
        self.first += ring.P
        self.second += ring.P

    def record(self, time, row, low, high):
        length = high-low
        value = row >> (self.width+low) & ((1 << length)-1)
        bits = f"{value:0{length}b}"[::-1]
        key = time, low, length
        if self.samples.setdefault(key, bits) != bits:
            raise AssertionError(("inconsistent shared sample", key))

    def left(self, bits):
        below = bits & ((1 << (self.width-2))-1)
        if not below:
            raise ValueError("replay strip too narrow")
        return below.bit_length()-1-self.width

    def compare(self):
        self.b = ring.move(self.b, self.width, ring.P)
        self.second += ring.P
        ray = self.left(self.a ^ self.b)
        self.record(self.first, self.a, ray, -2)
        self.record(self.second, self.b, ray, -2)
        self.checks.append((self.first, self.second, ray))
        return ray

    def records(self):
        best = -2
        while True:
            ray = self.left(self.a)
            self.record(self.first, self.a, ray, -2)
            if ray < best:
                best = ray
                self.record(self.first, self.a, 2, 16)
                display = Record(self.first, *sample(self.a, self.width))
                self.samples[self.first+1, 9, 1] = str(int(display.gate))
                yield display
            self.together()

    def verify(self, backend):
        return ring.verify(ring.BASE, self.samples, self.width, backend)


def detect(pair):
    scan, depth = Scan(), Depth()
    for event in scan.tokens(pair.records()):
        if event.lit:
            depth.update(pair.compare())
        else:
            return scan.result(depth.missed)
    raise ValueError("missing terminal")


def replay(word, backend="auto", width=96):
    pair = Pair(launch(TARGET, 0, 0, word), width)
    verdict = detect(pair)
    if verdict != (source(word) is not None):
        raise AssertionError(("wrong signal", word, verdict))
    return pair.verify(backend), verdict, pair.checks


def schedule(intervals, backend="auto", width=128, start=13):
    """Isolate the physical comparison at arbitrary token spacings.

    This test supplies tokens independently of the first-pass receiver.
    It is a component test, not a marked program run.
    """
    pair, depth = Pair(start, width), Depth()
    for m, interval in enumerate(intervals, 1):
        if interval < 1:
            raise ValueError("expected positive strobe intervals")
        for _ in range(interval):
            pair.together()
        depth.update(pair.compare())
        if depth.missed != (m.bit_count() > 1):
            raise AssertionError(("record", m, depth))
    return pair.verify(backend), pair.checks


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", default="1")
    parser.add_argument("--tokens", type=int, default=128)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, signal, comparisons = replay(args.replay, args.backend)
    print(name, "signal", signal, "comparisons", comparisons)
    spans = [1+(7*i*i) % 13 for i in range(args.tokens)]
    name, comparisons = schedule(spans, args.backend)
    print(name, "isolated comparisons", len(comparisons))
