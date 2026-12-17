"""Replay the padded latch and its two-high modulo-seven receiver.

The external Walker's exact read dates come from the octal Queue identity.
The pair test certifies the latch on executions with the Edge.Last guarantee.
"""
from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program, binary
from research.track.clock.track_clock import Pulse
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode


def stretch(raw, start=0):
    """Keep each command, padding X highs before and Y highs after."""
    return "".join("0" if b == "0" else "0"*16+"1" if (start+i) % 4 < 2 else "1"+"0"*8
                   for i, b in enumerate(binary(raw)))


def program(payload):
    if len(payload) % 7 != 3:
        raise ValueError("payload length must equal 3 modulo 7")
    return Program(tuple(stretch(rule) for rule in latch(payload).rules))


def tape(word):
    if not word:
        raise ValueError("nonempty input required")
    return stretch(encode(word))


def clock(payload, word, commands=256, *, literal=False):
    """Exact command dates through the bound, using the expanded CTS tape."""
    p, raw = program(payload), tape(word)
    period = Board(0, header(p)).P
    if literal:
        period <<= len(raw)+1
    offset = 1 if literal else -period*(1+body(raw))
    for i, (_, queue) in enumerate(p.states(raw, commands)):
        scale = period << (3*i)
        launch = offset+scale*(1+body(queue))
        yield Pulse(launch, launch+3*scale, queue[0])


def highs(payload, word, commands=256, *, literal=False, delay=0):
    """Receive every high, in order, at a common delay."""
    if delay < 0:
        raise ValueError("negative delay")
    for pulse in clock(payload, word, commands, literal=literal):
        if pulse.head == "1":
            yield pulse.read+delay


def detect(dates, *, literal=False, delay=None):
    """Confirm on each second high. With known delay require both phases."""
    if delay is not None and delay < 0:
        raise ValueError("negative delay")
    left, right = (4, 0) if literal else (1, 6)
    previous = None
    for i, date in enumerate(dates):
        if date < 0 or previous is not None and date <= previous:
            raise ValueError("dates must be nonnegative and strictly increasing")
        if previous is not None and (date-previous) % 7 == (right-left) % 7:
            if delay is None or (previous-delay) % 7 == left:
                yield i
        previous = date


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--payload", default="001")
    ap.add_argument("--word", default="00000000000")
    ap.add_argument("--commands", type=int, default=1600)
    ap.add_argument("--literal", action="store_true")
    ap.add_argument("--delay", type=int, default=0)
    args = ap.parse_args()
    times = tuple(highs(args.payload, args.word, args.commands,
                        literal=args.literal, delay=args.delay))
    print("high residues", "".join(str(t % 7) for t in times))
    print("gap matches", list(detect(times, literal=args.literal)))
    print("phase matches", list(detect(times, literal=args.literal, delay=args.delay)))


if __name__ == "__main__":
    main()
