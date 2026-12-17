"""Finite signal-line checks on raw stationary captures.

The proof in TrackLyricWestProbeEchoCM uses a separate local line,
which does not modify the observed Rule 30 installation. Tiny one-rule
controls below start a fresh signal line for each captured interval.
Their first result can arrive after capture two has to begin. The
proved timing margin for feedback is for the complete eight-rule tables.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_lyric.station.track_lyric_probe import Book, survey
from research.track_lyric.station.track_lyric_station import calibrate
from research.track_lyric.sync.track_lyric_sync import initial, measure
from research.track_lyric.west.track_lyric_west import width


class Drum:
    """Sparse positions for a unit-speed signal and a three-tick mirror."""

    def __init__(self):
        self.delay = 2
        self.mirror = 0
        self.pause = 3
        self.position = 0
        self.direction = 1
        self.color = 0

    def step(self):
        self.pause -= 1
        if not self.pause:
            self.pause = 3
            self.mirror += 1
        if self.delay:
            self.delay -= 1
            if self.delay:
                return
        else:
            self.position += self.direction
        if not self.position:
            self.direction = 1
            self.color = (self.color+1) % 3
        elif self.position == self.mirror and self.pause == 3:
            self.direction = -1


def echoes(pairs):
    """Pack the time bits in each lane, returning flags at two-tick spacing.

    The successor pair comes from two consecutive previous-lane packets.
    For the first column, bit i is A[i+1] xor (A[i] or B[i]).
    Successive columns lose one packet at their leading end. The
    final marked packet is alone exactly when the top mask reaches one.
    """
    if not pairs or any(z not in ("00", "01", "10", "11") for z in pairs):
        raise ValueError("need a nonempty word of binary pairs")
    a, b = (int("".join(z[j] for z in reversed(pairs)), 2) for j in (0, 1))
    n = len(pairs)
    top = 1 << (n-1)
    pilot, hop = 0, 2
    for j in range(n):
        yield bool((a | b) & top), hop == 2 and pilot == n+j, top == 1
        pilot += hop
        hop = 5-hop
        mask = top-1
        a, b = ((a >> 1) ^ (a | b)) & mask, a & mask
        top >>= 1


@dataclass(frozen=True)
class Answer:
    lag: int
    last: int
    reference: int
    sampled: int

    @property
    def alarm(self):
        return self.reference == self.sampled


def listen(wires):
    """Two local clocks, two color holds and two timing counters."""
    reference, sampled = 0, 0
    first, second = Drum(), None
    age, last = 0, 0
    for occupied, anchor, done in wires:
        if anchor:
            reference = first.color
            second = Drum()
        if occupied:
            sampled = second.color if second else 0
            last = age
        if done:
            return Answer(age, last, reference, sampled)
        for _ in range(2):
            first.step()
            if second:
                second.step()
            age += 1
    raise ValueError("missing completion pulse")


def replay(program, word, through, backend="auto"):
    """Check the signal line on each finite capture in the raw test range."""
    book = Book.make(program)
    upper = through//(12*book.period)
    if not word.startswith("1") or not upper or book.period*(body(word)+1)+1 > through:
        raise ValueError("need a leading high and a longer horizon")
    controls = calibrate(program, width(upper), limit=through)
    row = encode(program, word, backend)
    method, raw = sample(row, [(t, 0, 2) for t in range(through+1)], backend)
    count = survey(controls, raw)
    start, wait = initial(book, count)
    last_done = 0
    results = []
    while wait is not None and start+wait <= through:
        n = 3 << ((wait//3).bit_length()-1)
        end = start+wait
        block = raw[end-n+1:end+1]
        answer = listen(echoes(block))
        depth = answer.last//2
        result = measure(book, depth)
        if (answer.last != end-row.start or answer.lag != 2*(n-1)
                or answer.alarm != (result.wait is None)):
            raise AssertionError((answer, result, end))
        overlap = end-n < last_done
        last_done = end+answer.lag
        results.append((end, n, answer, overlap))
        start, wait = end, result.wait

    if count != len(word):
        raise AssertionError("bad initial size")
    states = program.states(word, len(results))
    next(states)
    for end, n, answer, _ in results:
        _, tape = next(states)
        if answer.alarm != (not tape):
            raise AssertionError((end, answer, tape))
    return method, results


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="0")
    ap.add_argument("--word", default="1")
    ap.add_argument("--through", type=int, default=265792)
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    method, results = replay(Program(tuple(args.rules.split(","))),
                             args.word, args.through, args.backend)
    print(f"{method}  independent capture checks")
    for end, n, answer, overlap in results:
        label = "  overlaps previous feedback" if overlap else ""
        print(f"end {end}  pairs {n}  last echo +{answer.last}  "
              f"done {end+answer.lag}  colors {answer.reference},{answer.sampled}  "
              f"alarm {int(answer.alarm)}{label}")


if __name__ == "__main__":
    main()
