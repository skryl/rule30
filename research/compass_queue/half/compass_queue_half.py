"""Three one-way heads on the record streams of the original Queue and Ring.

The controller sees one bit and coincidences of positions. The simulator's
iterator cache models independent access to a single read-only diagram.
The two providers below are separate. One computes the proved arithmetic
record law. The other evolves every intervening Rule 30 tick on an exact
strip and checks the recorded windows with the native light-cone runner.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import tee

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("01", "", "", "1000"))
SMALL = Program(("",))


@dataclass(frozen=True)
class Spot:
    time: int
    lit: bool


def race(spots):
    """Three one-way cursors. A moves twice, B once, C waits or catches A."""
    front, slow, checkpoint = tee(spots, 3)
    if not next(front).lit:
        return False
    next(slow)
    next(checkpoint)
    if not next(front).lit:
        return False
    b, c = next(slow), next(checkpoint)
    a = next(front)
    while True:
        if b.time == c.time:
            if not a.lit:
                return False
            while c.time != a.time:
                c = next(checkpoint)
        if not a.lit:
            return True
        a = next(front)
        if not a.lit:
            return True
        a = next(front)
        b = next(slow)


def dial(records):
    """Read the complement of ray +2 at records 0, 7, 14, ... ."""
    while True:
        t, bit = next(records)
        yield Spot(t, not bit)
        for _ in range(6):
            next(records)


def depth(records):
    """At records 4, 11, 18, ... read the latest gap modulo three."""
    for _ in range(3):
        next(records)
    while True:
        v, _ = next(records)
        t, _ = next(records)
        yield Spot(t, (v+1) % 3 == t % 3)
        for _ in range(5):
            next(records)


def arithmetic(word, on_ring):
    """Reference clock only. Queue doesn't need the second field."""
    s = (ring if on_ring else queue).launch(0, word)
    m = s
    while True:
        yield m-s, (m % 13 == 0 if on_ring else None)
        m += m & -m


def source(n):
    """Return first marked instruction or None at an actual empty tape."""
    if n < 0:
        raise ValueError("negative block count")
    for step, (phase, word) in enumerate(PROGRAM.states("1000"*n, 12*n)):
        if not word:
            return None
        if phase == 2 and word.startswith("1"):
            return step
    raise AssertionError("neither endpoint reached in the direct source check")


def check(bound):
    """Compare arithmetic records of both boards with direct tag runs."""
    if bound < 0:
        raise ValueError("negative bound")
    positives = 0
    for n in range(bound+1):
        ok = source(n) is not None
        if ok != bool(n & (n-1)):
            raise AssertionError(("source", n))
        for on_ring, select in ((False, depth), (True, dial)):
            if race(select(arithmetic("1000"*n, on_ring))) != ok:
                raise AssertionError((on_ring, n))
        positives += ok
    return positives


def physical(bits, width, stride, samples, origin, on_ring):
    """Blanks below ray -2 on every strobe. Only strict records matter."""
    mask = (1 << (width-2))-1
    t, best = 0, -1
    while True:
        lower = bits & mask
        if not lower:
            raise ValueError("replay strip too narrow")
        blanks = width-2-lower.bit_length()
        tick = origin+t*stride
        samples[tick, -3-blanks, 1+blanks] = "1"+"0"*blanks
        if blanks > best:
            best = blanks
            data = None
            if on_ring:
                data = bits >> (width+2) & 1
                samples[tick, 2, 1] = str(data)
            yield t, data
        t += 1
        bits = ring.move(bits, width, stride)


def replay(n, on_ring, backend="auto", width=96):
    """Unskipped physical replay. Use the one-empty-rule Queue carrier.

    The Queue theorem holds for every header. This small carrier has
    32-tick strobes. The four-rule header itself needs 2**48 ticks per
    strobe. A width limit here is a replay resource only.
    """
    if n < 0 or width < 3:
        raise ValueError("invalid replay parameters")
    word = "1000"*n
    if on_ring:
        base, stride, select, s = ring.BASE, ring.P, dial, ring.launch(0, word)
    else:
        q = Board(0, queue.header(SMALL))
        base, stride, select, s = Row(q.header), q.P, depth, queue.launch(0, word)
    origin = stride*s+1
    samples = {}
    bits = ring.move(ring.raw(base, width), width, origin)
    measured = physical(bits, width, stride, samples, origin, on_ring)
    expected = arithmetic(word, on_ring)
    seen = []

    def compare():
        for row in measured:
            want = next(expected)
            if row != want:
                raise AssertionError((row, want))
            seen.append(row)
            yield row

    signal = race(select(compare()))
    if signal != (source(n) is not None):
        raise AssertionError(("alarm", signal, n))
    name = ring.verify(base, samples, width, backend, chunk=16384)
    return name, signal, seen


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=64)
    parser.add_argument("--replay", choices=("ring", "queue"))
    parser.add_argument("--blocks", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(f"{check(args.bound)} marked cases among {args.bound+1} inputs")
    if args.replay:
        device, result, events = replay(args.blocks, args.replay == "ring", args.backend)
        print(device, "signal", result, "records", events)
