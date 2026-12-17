"""Check a clock modulo four, a physical equality test and a reusable write."""
import argparse
import json

from research.general.channel.channel import certify, encode, observe
from research.general.packets.relay import ROOT, expand
from research.general.weighted.weighted import TRIT

SPEC = json.loads((ROOT/"docs/clock4.json").read_text())
CLOCK, BIT = SPEC["states"], SPEC["bits"]
READ, WRITE, BRANCH = SPEC["read"], SPEC["write"], SPEC["conditional"]


def verify():
    for q, state in enumerate(CLOCK):
        assert len(state) == 230 and state.startswith(TRIT.states[1])
        assert int(state[89])+2*int(state[125]) == q
        certify("B", state, CLOCK[(q+1)%4], 12)
        certify(READ, state, BIT[int(q == 2)], 912)
    for b, result in enumerate(BIT):
        assert result.startswith(TRIT.states[b]) and int(result[8]) == b
        certify(WRITE, result, CLOCK[2*b], 864)
        certify(BRANCH, result, CLOCK[1+b], 804+24*b)
        state = CLOCK[2*b]
        assert int(state[124]) == b
        certify(READ, state[:124]+str(1-b)+state[125:], BIT[1-b], 912)

def replay(initial, program, right="0"):
    """Compare every full checkpoint word to the literal evolution."""
    q, tick, j = initial, 0, 0
    steps = []
    for wait, branch in program:
        if wait < 0:
            raise ValueError("wait must be nonnegative")
        for _ in range(wait):
            q = (q+1)%4
            steps.append(("B", 12, CLOCK[q], "dwell", q))
        b = int(q == 2)
        steps.append((READ, 912, BIT[b], "read", b))
        if branch:
            q = b+1
            steps.append((BRANCH, 804+24*b, CLOCK[q], "conditional", q))
        else:
            q = 2*b
            steps.append((WRITE, 864, CLOCK[q], "write", q))
    row = encode(CLOCK[initial], [word for word, *_ in steps], 0, right)
    windows = []
    for word, ticks, target, _, _ in steps:
        tick += ticks
        j += ticks-len(expand(word))
        windows.append((tick, j, len(target)))
    for (t, site, _), step, raw in zip(windows, steps, observe(row, windows)):
        _, _, target, name, logical = step
        assert raw == target
        value = int(raw[8]) if name == "read" else int(raw[89])+2*int(raw[125])
        assert logical == value
        yield dict(tick=t, site=site, action=name, value=value)


def loop(initial, periods=3, flip=None, right="0"):
    row = encode(CLOCK[2*initial], [READ, WRITE], 0, right, repeat=True)
    edit = None if flip is None else (1776*flip, 124-810*flip)
    windows = []
    for k in range(periods):
        t, j = 1776*k, -810*k
        windows.extend([(t, j+124, 1), (t+912, j-262, 1)])
    for (tick, site, _), raw in zip(windows, observe(row, windows, edit)):
        yield dict(tick=tick, site=site, bit=int(raw))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="*", help="Dwell count, optionally ending in c for a conditional write")
    parser.add_argument("--phase", type=int, choices=range(4), default=0)
    parser.add_argument("--loop", type=int, help="Repeat the two-packet memory loop")
    parser.add_argument("--flip", type=int, help="Flip offset 124 before this read (from zero)")
    args = parser.parse_args()
    if args.loop is not None:
        if args.phase%2 or args.commands or args.loop < 1:
            parser.error("choose an even initial phase, no commands, and a positive loop count")
        if args.flip is not None and not 0 <= args.flip < args.loop:
            parser.error("choose a flip within the loop")
        events = loop(args.phase//2, args.loop, args.flip)
    else:
        if not args.commands or args.flip is not None:
            parser.error("supply one or more commands, or use --loop")
        if any(not c.removesuffix("c").isdecimal() for c in args.commands):
            parser.error("a command must be a nonnegative integer optionally ending in c")
        events = replay(args.phase, [(int(c.removesuffix("c")), c.endswith("c")) for c in args.commands])
    for event in events:
        print(json.dumps(event))
