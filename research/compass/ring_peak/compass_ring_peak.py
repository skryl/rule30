"""Read the unmodified Ring using record blank runs and adjacent colours."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import pairwise

from research.compass.pilot.compass_pilot import FLAG, TRANSITION
from research.compass.ring.compass_ring import BASE, P, PILOT, launch, move, raw, verify
from research.general.rule30.rule30 import words
from research.watch_head.pilot.watch_head_pilot import DISPLAY


# Keys are readings of the earlier and the later record. Values give
# the input bit and its program slot. No count of elapsed ticks is used.
PAIRS = {
    (8, 9): ("0", 0), (10, 11): ("1", 0),
    (11, 1): ("0", 1), (4, 7): ("1", 1),
    (7, 3): ("0", 2), (12, 8): ("1", 2),
    (0, 1): ("$", 0), (0, 3): ("$", 1), (0, 9): ("$", 2),
}


@dataclass(frozen=True)
class Event:
    first: int
    second: int
    bit: str
    slot: int
    alarm: bool


def read(records):
    """Timing tags are diagnostic. Only the previous colour and DFA key persist."""
    key = 0
    for (t, a), (u, b) in pairwise(records):
        if (a, b) in PAIRS:
            bit, phase = PAIRS[a, b]
            if bit != "$":
                key = TRANSITION[key][int(bit)]
            yield Event(t, u, bit, phase, bit == "$" and FLAG[key])


def physical(bits, width, samples=None, offset=0):
    """Supply successive records, stopping only when the caller stops.

    A finite strip is a replay resource. Report truncation if the first
    one below ray -2 is outside this strip.
    """
    if width < 3:
        raise ValueError("need at least three lower rays")
    mask = (1 << (width-2))-1
    t, best = 0, -1
    while True:
        lower = bits & mask
        if not lower:
            raise ValueError("replay strip too narrow")
        blanks = width-2-lower.bit_length()
        if samples is not None:
            samples[offset+P*t, -3-blanks, 1+blanks] = "1"+"0"*blanks
        if blanks > best:
            best = blanks
            lamps = bits >> (width+7) & 31
            if samples is not None:
                samples[offset+P*t, 7, 5] = f"{lamps:05b}"[::-1]
            yield t, DISPLAY.index(lamps)
        t += 1
        bits = move(bits, width, P)


def arithmetic(word, extra=8):
    """Independent record-time calculation, including post-terminal records."""
    s = launch(0, word)
    end = 14 * 16**len(word)
    t = s
    while t <= end or extra > 0:
        yield t-s, t % 13
        if t > end:
            extra -= 1
        t += t & -t


def expected(word):
    """Reference suffixes, time tags and a direct three-pass pilot run."""
    s = launch(0, word)
    states = PILOT.states(word, len(word)+4*word.count("1"))
    marked = any(i == 2 and tape.startswith("1") for i, tape in states)
    for j, bit in enumerate(word+"$"):
        t = launch(j, word[j:])-s
        yield Event(t, t+16**j, bit, j % 3, bit == "$" and marked)


def check(bound):
    total = 0
    for word in words(bound):
        got = list(read(arithmetic(word)))
        want = list(expected(word))
        if got != want:
            raise AssertionError((word, got, want))
        total += len(got)
    return total


def replay(word, backend="auto", width=80):
    """Verify every observed bit, including all non-record strobes, from BASE."""
    origin = P*launch(0, word)+1
    bits = move(raw(BASE, width), width, origin)
    samples, events = {}, []
    for event in read(physical(bits, width, samples, origin)):
        events.append(event)
        if event.bit == "$":
            break
    name = verify(BASE, samples, width, backend)
    want = list(expected(word))
    if events != want:
        raise AssertionError((word, events, want))
    return name, events


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="001")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--bound", type=int)
    args = parser.parse_args()
    if args.bound is not None:
        print(f"Checked {check(args.bound)} events through length {args.bound}")
    device, stream = replay(args.word, args.backend)
    print(f"{device}, {P} ticks per strobe")
    print("strobe    next    bit     slot     alarm")
    for e in stream:
        print(f"{e.first:6}  {e.second:6}      {e.bit}        {e.slot}         {int(e.alarm)}")
