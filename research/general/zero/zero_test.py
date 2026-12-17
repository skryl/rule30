"""Compile and physically replay timed zero tests with follow-on programs."""
import argparse
from functools import cache
import json

from research.general.channel.channel import observe
from research.general.packets.relay import expand, packed
from research.general.rule30.rule30 import Row
from research.general.weighted.weighted import OPS, TRIT, product, signs
from research.general.counted.wire import B

H = "101101111000000111000111111"
GUARD = B+B


def wire(commands):
    return "".join(B if c == " " else expand(OPS[c][0]) for c in reversed(commands))


@cache
def drive():
    """Two border bits per tick of the 384-tick header cycle."""
    x, mask = packed(H), (1 << len(H))-1
    out = []
    for _ in range(32):
        x |= packed(GUARD) << len(H)
        for _ in range(12):
            out.append(x & 3)
            x ^= (x >> 1) | (x >> 2)
        x &= mask
    assert x == packed(H)
    return out


def restore(pair, byte):
    """One right-to-left scan. The rightmost site is in bit seven."""
    for i in reversed(range(8)):
        pair = (pair << 1) | (((byte >> i) & 1) ^ bool(pair & 3))
    return pair & 255


INVERSE = bytes(restore(pair, byte) for pair in range(4) for byte in range(256))


@cache
def preload(tick, future):
    """Only the schedule and the desired continuation enter this compiler."""
    target = GUARD[-24:]+wire(future)
    size = (len(target)+7)//8
    # Extra bits are at the far left and cannot influence this inverse.
    data = bytearray(packed(target.zfill(8*size)).to_bytes(size, "big"))
    inputs = drive()
    for t in reversed(range(tick)):
        pair = inputs[t%384]
        for j, byte in enumerate(data):
            data[j] = INVERSE[(pair << 8)+byte]
            pair = data[j] & 3
    return f"{int.from_bytes(data, 'big'):0{8*size}b}"[::-1][-len(target):]


def encode(word, future="BP", square=False, right="0"):
    """No count is evaluated here. Three copies give a gap of at least 36 ticks."""
    program = product(word, word) if square else signs(word)
    cost = 54*len(program)+18
    slot = (cost+31)//32
    tick = 384*slot+36
    prefix = preload(tick, future)
    packets = program*3+"B"+" "*(32*slot-cost)
    return Row(prefix+H+GUARD+wire(packets)+TRIT.states[1], -len(prefix), "0", right), tick

def replay(word, future="BP", square=False, right="0"):
    """Sample one trajectory. Read the trit before interpreting the next packet."""
    row, start = encode(word, future, square, right)
    if not square and word.count("+") < word.count("-"):
        raise ValueError("a negative final sum requires square mode")
    n = -row.start
    windows = [(start, start-n, n+16)]
    windows += sorted((t, t-326*i, 16) for i in range(1, len(future)+1)
                      for t in range(start+204*i, start+228*i+1, 12))
    samples = dict(zip(windows, observe(row, windows)))
    raw = samples[windows[0]]
    assert raw[:-16] == GUARD[-24:]+wire(future)
    q = TRIT.states.index(raw[-16:])
    assert q in (0, 1)
    yield dict(action="test", tick=start, site=start, state=q)
    t = start
    for i, c in enumerate(future, 1):
        _, action, deltas = OPS[c]
        t += 216+12*deltas[q]
        j = t-326*i
        value = TRIT.states.index(samples[t, j, 16])
        assert value == action[q]
        q = value
        yield dict(action=c, tick=t, site=j, state=q)


def unary(word, right="0"):
    """The same row emits one 1 per remaining unit followed by a 0."""
    return Row(H+GUARD+wire(signs(word)*32+"B"+" "*14)+TRIT.states[1], 0, "0", right)

def countdown(word, right="0", from_zero=False):
    """The poll schedule and stopping bound depend only on the input length."""
    row = unary(word, right)
    slot = 36*len(word)+1
    windows = [(384*i+36, 384*i+36, 16) for i in range(0 if from_zero else slot, slot+len(word)+1)]
    if not from_zero and word.count("+") < word.count("-"):
        raise ValueError("negative sums finish before the nominal slot")
    for (t, j, _), raw in zip(windows, observe(row, windows)):
        value = TRIT.states.index(raw)
        assert value in (0, 1)
        yield dict(tick=t, site=j, state=value)
        if value == 0:
            return
    raise AssertionError("no stop within the length bound")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["signed", "square", "countdown", "all"])
    parser.add_argument("word", help="sign string over + - .")
    parser.add_argument("--future", default="BP", help="Follow-on packet sequence over ABMPN")
    args = parser.parse_args()
    if set(args.word)-set("+-.") or set(args.future)-OPS.keys():
        parser.error("unknown input symbol or packet")
    if args.mode in ("signed", "countdown") and args.word.count("+") < args.word.count("-"):
        parser.error("use square or all for a negative total")
    result = (countdown(args.word, from_zero=args.mode == "all") if args.mode in ("countdown", "all")
              else replay(args.word, args.future, args.mode == "square"))
    for event in result:
        print(json.dumps(event))
