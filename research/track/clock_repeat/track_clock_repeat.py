"""Late-start pulse detector on the nonerasing eight-rule program.

These small, editable words illustrate the two outcomes. The full
interpreter theorem uses Latch.Script.program and compiled inputs.
"""
from argparse import ArgumentParser
from itertools import islice

from research.general.rule30.rule30 import Program
from research.track.clock.track_clock import detect, schedule
from research.track.signal.track_signal import encode, table


def latch(payload):
    rules = list(table(payload))
    rules[4] = "0000" + encode("0", 2)
    rules[5] = encode(payload, 2) + rules[4]
    return Program(tuple(rules))


def pulses(payload, word, commands=256):
    if not word:
        raise ValueError("Latch needs a nonempty input")
    yield from schedule(latch(payload), word, commands)


def listen(dates, start):
    """Reset on pulse start. Return confirming pulse numbers in this block."""
    if start < 0:
        raise ValueError("negative start")
    block = tuple(islice(dates, start, start+61))
    if len(block) != 61:
        raise ValueError("need 61 consecutive pulses")
    return [start+j+1 for j in detect(block)]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--payload", default="010")
    ap.add_argument("--word", default="00000")
    ap.add_argument("--start", type=int, default=201)
    args = ap.parse_args()
    series = pulses(args.payload, args.word, args.start+60)
    alarms = listen((x.read for x in series), args.start)
    print(f"pulses {args.start} through {args.start+60}, confirmations {alarms}")


if __name__ == "__main__":
    main()
