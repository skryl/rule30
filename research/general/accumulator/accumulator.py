"""Add a signed total to an independent register on one Rule 30 orbit."""
import argparse
from functools import cache
import json

from research.general.channel.channel import observe
from research.general.rule30.rule30 import Row
from research.general.weighted.weighted import signs, TRIT
from research.general.zero.zero_test import H, GUARD, drive, wire


def advance(x, width, ticks=384):
    """Reference strip driven only by the known two-bit clock boundary."""
    mask = (1 << width)-1
    for pair in drive()[:ticks]:
        x |= pair << width
        x = (x ^ ((x >> 1) | (x >> 2))) & mask
    return x


@cache
def layout(bits):
    """Distances to the left of the header, low phase bit first."""
    if bits < 1:
        raise ValueError("choose a positive register width")
    taps = []
    width = 16
    while True:
        x = 0
        taps.clear()
        for phase in range(1, (1 << (bits-1))+1):
            x = advance(x, width)
            if phase & (phase-1) == 0:
                if not x:
                    break
                taps.append(width+1-x.bit_length())
        if len(taps) == bits:
            return tuple(taps)
        # The leading 1 has moved exactly two sites per tick.
        if width >= 768 << (bits-1):
            raise AssertionError("no toggle within the proven bound")
        width *= 2


@cache
def codebook(bits):
    """Inputs at the start of a period and outputs 36 ticks into it."""
    taps = layout(bits)
    width = taps[-1]
    x = 0
    seeds, decode = [], {}
    for m in range(1 << bits):
        seeds.append(f"{x:0{width}b}"[::-1])
        poll = advance(x, width, 36)
        key = "".join(str((poll >> (width-j)) & 1) for j in taps)
        if key in decode:
            raise AssertionError("register phases collided")
        decode[key] = m
        x = advance(x, width)
    assert x == 0
    return seeds, decode


def encode(word, bits, initial, right="0"):
    """Compile using length and initial phase. Never evaluate the sign sum."""
    seeds, _ = codebook(bits)
    patch = seeds[initial % len(seeds)]
    program = signs(word)
    base = 18*len(program)+1
    extra = -base % len(seeds)
    commands = program*32+"B"+" "*(14+32*extra)
    data = patch+H+GUARD+wire(commands)+TRIT.states[1]
    return Row(data, -len(patch), "0", right), base+extra


def replay(word, bits, initial, right="0"):
    row, start = encode(word, bits, initial, right)
    if word.count("+") < word.count("-"):
        raise ValueError("the final count must be nonnegative")
    taps = layout(bits)
    _, decode = codebook(bits)
    width = taps[-1]
    times = [384*(start+i)+36 for i in range(len(word)+1)]
    windows = [(t, t-width, width+16) for t in times]
    for t, sample in zip(times, observe(row, windows)):
        q = TRIT.states.index(sample[width:])
        raw = "".join(sample[width-j] for j in taps)
        yield dict(tick=t, site=t, trit=q, raw=raw, value=decode[raw])
        if q == 0:
            return
    raise AssertionError("no stop within the length bound")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="sign word over + - . with nonnegative total")
    parser.add_argument("--bits", type=int, default=3)
    parser.add_argument("--initial", type=int, default=0)
    args = parser.parse_args()
    if set(args.word)-set("+-.") or args.bits < 1 or args.word.count("+") < args.word.count("-"):
        parser.error("use a positive width and a sign word with nonnegative total")
    for event in replay(args.word, args.bits, args.initial):
        print(json.dumps(event))
