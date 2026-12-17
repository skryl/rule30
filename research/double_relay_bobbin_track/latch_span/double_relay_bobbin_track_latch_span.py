"""Three consecutive Walker highs of equal phase modulo seven.

The Walker schedule is computed from the source ledger. No elapsed-time
Rule 30 simulation or physical implementation of a pulse sender is assumed.
"""
from argparse import ArgumentParser
from collections import deque

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.general.rule30.rule30 import Program, binary
from research.track.clock.track_clock import Pulse
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode


def program(payload):
    """Extend only appendants 2 and 3. The clock theorem uses |payload|=3 mod 7."""
    if len(payload) % 7 != 3:
        raise ValueError("payload length must equal 3 modulo 7")
    rules = list(latch(payload).rules)
    for k in (2, 3):
        rules[k] += "0"*16
    return Program(tuple(rules))


def tape(word):
    if not word:
        raise ValueError("nonempty input required")
    return "".join(encode(b)+"0"*16 for b in binary(word))


def clock(payload, word, commands=256, *, literal=False):
    """Time each command 0 through commands on the prepared or literal seed."""
    if commands < 0:
        raise ValueError("negative command limit")
    p = program(payload)
    raw = tape(word)
    period = Board(0, header(p)).P
    if literal:
        period <<= len(raw)+1
    elapsed = period*(1+body(raw))+1 if literal else 0
    queue = deque(raw)
    extent = 3*len(raw)
    durations = tuple(period*body(rule) for rule in p.rules)
    for i in range(commands+1):
        bit = queue.popleft()
        scale = period << (3*i)
        yield Pulse(elapsed, elapsed+3*scale, bit)
        if bit == "1":
            rule = p.rules[i % 8]
            elapsed += scale + (durations[i % 8] << extent)
            extent += 3*len(rule)
            queue.extend(rule)
        else:
            elapsed += 3*scale


def highs(payload, word, commands=256, *, literal=False, delay=0):
    """Deliver every high, in order, with the same nonnegative transport delay."""
    if delay < 0:
        raise ValueError("negative delay")
    for pulse in clock(payload, word, commands, literal=literal):
        if pulse.head == "1":
            yield pulse.read+delay


def detect(dates, *, residue=5):
    """Indices of confirming highs. Use residue=None for unknown constant delay."""
    if residue is not None and residue not in range(7):
        raise ValueError("residue outside 0..6")
    previous = -1
    phase, streak = None, 0
    for i, date in enumerate(dates):
        if date <= previous:
            raise ValueError("dates must be nonnegative and strictly increasing")
        previous = date
        current = date % 7
        if residue is not None and current != residue:
            streak = 0
        elif phase == current:
            streak = min(streak+1, 3)
        else:
            streak = 1
        phase = current
        if streak == 3:
            yield i


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--payload", default="010")
    ap.add_argument("--word", default="00000")
    ap.add_argument("--commands", type=int, default=600)
    ap.add_argument("--literal", action="store_true")
    ap.add_argument("--delay", type=int, default=0)
    args = ap.parse_args()
    times = tuple(highs(args.payload, args.word, args.commands,
                        literal=args.literal, delay=args.delay))
    print("high residues", "".join(str(t % 7) for t in times))
    print("confirmations", list(detect(times, residue=(5+args.delay) % 7)))


if __name__ == "__main__":
    main()
