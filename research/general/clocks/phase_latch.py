"""Replay seven timed instructions and a permanent two-speed control loop."""
import argparse
import json

from research.general.channel.channel import certify, encode, observe
from research.general.packets.relay import ROOT, expand
from research.general.weighted.weighted import TRIT
from research.general.counted.wire import B

SPEC = json.loads((ROOT/"docs/phase-latch.json").read_text())
OPS = SPEC["ops"]
CLOCK = SPEC["states"]
REG = TRIT.states[::2]
WRITE, READ = SPEC["write"], SPEC["read"]


def verify():
    """Check all four seams, including arbitrary right continuations."""
    for b in (0, 1):
        certify(WRITE, REG[b], CLOCK[b], 264)
        certify(READ, CLOCK[b], REG[b], 240)
        certify("B", REG[b], REG[b], 12)
        certify("B", CLOCK[b], CLOCK[b^1], 12)
        assert int(CLOCK[b][26]) == int(REG[b][1]) == b
        for packet, delta in OPS.values():
            assert len(expand(packet)) == 760
            certify(packet, CLOCK[b], CLOCK[(b+delta[b])%2], 504+12*delta[b])
    packet = OPS["add_if_even"][0]
    certify(packet, CLOCK[0], B+B, 504)
    edited = CLOCK[0][:26]+"1"+CLOCK[0][27:]
    certify(packet, edited, CLOCK[1], 504)


def reference(commands, initial=0):
    h = 0
    for name in commands:
        h += OPS[name][1][(initial+h)%2]
    return (initial+h)%2, h


def block(commands):
    return [WRITE, *(OPS[c][0] for c in commands), READ]


def seed(commands, initial=0, right="0"):
    return encode(REG[initial], block(commands), 272*len(commands)+236, right)


def decode(bits):
    """Only the first mismatch with B and the length of this scan are needed."""
    n = (len(bits)-16)//120
    pos = next(i for i, c in enumerate(bits) if c != B[i%20])
    tile, phase = divmod(pos, 20)
    b = (8, 1).index(phase)
    if bits[20*tile:20*tile+16] != REG[b]:
        raise ValueError("invalid register")
    return b, tile-4*n


def replay(commands, initial=0, right="0"):
    n = len(commands)
    bits, = observe(seed(commands, initial, right), [(528*n+504, -80*n, 120*n+16)])
    return decode(bits)

def trace(blocks, initial=0, right="0"):
    """Full intermediate words on a single physical run, including chained blocks."""
    tape = [packet for commands in blocks for packet in block(commands)]
    start = 272*len(blocks[0])+236 if len(blocks) == 1 else 0
    row = encode(REG[initial], tape, start, right)
    tick, j, b = 0, start, initial
    windows, targets = [], []
    for commands in blocks:
        tick, j = tick+264, j-136
        windows.append((tick, j, 40))
        targets.append(CLOCK[b])
        for name in commands:
            delta = OPS[name][1][b]
            b = (b+delta)%2
            tick, j = tick+504+12*delta, j-256+12*delta
            windows.append((tick, j, 40))
            targets.append(CLOCK[b])
        tick, j = tick+240, j-100
        windows.append((tick, j, 16))
        targets.append(REG[b])
    for (t, site, _), target, raw in zip(windows, targets, observe(row, windows)):
        assert raw == target
        yield dict(tick=t, site=site, raw=raw, bit=int(raw[1 if len(raw) == 16 else 26]))


def loop(periods=3, flip=None, right="0"):
    """A fixed 2,260-site period, an initial trit, and a blank or arbitrary right tail."""
    row = encode(REG[1], block(["flip", "add_if_even"]), 0, right, repeat=True)
    edit = None if flip is None else (780+3072*flip, -354-1448*flip)
    windows = []
    for k in range(periods):
        tick, j = 780+3072*k, -380-1448*k
        windows += [(tick, j+26, 1), (tick+504, j-230, 1)]
    for (tick, site, _), raw in zip(windows, observe(row, windows, edit)):
        yield dict(tick=tick, site=site, bit=int(raw))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="*", help=" ".join(OPS))
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--loop", type=int, help="Run this many pairs of rounds")
    parser.add_argument("--flip", type=int, help="Flip the clock sample in this pair (from zero)")
    args = parser.parse_args()
    if args.loop is not None:
        if args.loop < 1 or (args.flip is not None and not 0 <= args.flip < args.loop):
            parser.error("choose a positive pair count and a flip within that range")
        for event in loop(args.loop, args.flip):
            print(json.dumps(event))
    else:
        if args.flip is not None or set(args.commands)-OPS.keys():
            parser.error("use --flip with --loop, or enter commands from "+", ".join(OPS))
        for event in trace([args.commands], args.bit):
            print(json.dumps(event))
        bit, delay = replay(args.commands, args.bit)
        print(json.dumps(dict(bit=bit, delay=delay, tick=528*len(args.commands)+504, site=20*delay)))
