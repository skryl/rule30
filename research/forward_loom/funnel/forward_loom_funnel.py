"""Independent checks for Funnel's period-13 clock and raw Queue.

The finite input patches are large. Replay the exact one-sided gate
on all continuations, a full moving tap trajectory in the smallest
example, and the launch and reception arithmetic at arbitrary size.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_queue.overview.compass_queue import evolve, launch
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET, SAFE, WALL, crossing, tick, verify_safe

RULES = ("", "1", "11", "11")
CADENCE = 208
STOCK = 0x7B1115BC


def literal(bits, v):
    if v not in (0, 1) or any(b not in "01" for b in bits):
        raise ValueError("expected bits")
    return "".join(b+"000" for b in bits)+"0"+str(v)


class Dates(NamedTuple):
    contact: int
    site: int
    latency: int
    last_trial: int


def dates(bits):
    zero = literal("0"*len(bits), 1)
    limit = launch(3*(len(zero)+1), "11")
    ticks = CADENCE*(limit-launch(0, zero))
    phase = sum((int(b)*2) << (12*i) for i, b in enumerate(bits))
    contact = ticks-CADENCE*phase
    site = 41*(ticks+7)+33
    latency = 58+129*(ticks+7)
    return Dates(contact, site, latency, (contact+latency-25)//13)


def commands(bits, v, count):
    """External launch arithmetic, up to count moves or tape exhaustion."""
    word = literal(bits, v)
    start = launch(0, word)
    for i in range(count+1):
        yield i, CADENCE*(launch(3*i, word)-start), word
        if not word:
            return
        word = word[1:]+(RULES[i % 4] if word[0] == "1" else "")


def substrate():
    safe = SAFE
    for i in range(13):
        yield safe
        safe = {tick(x | (b << 11), CLOCK >> i & 1) % 2048
                for b in range(2) for x in safe}


def gate(v):
    """Maintain all possible clipped prefixes under arbitrary eastern bits."""
    if v not in (0, 1):
        raise ValueError("expected one bit")
    states, width = {STOCK | v << 32}, 33
    safe = tuple(substrate())
    for t in range(58):
        phase = (6+t) % 13
        c = CLOCK >> phase & 1
        if not c and any(x & 1 for x in states):
            if width < 16 or phase != 11 or any(x % 65536 != PACKET for x in states):
                raise AssertionError("premature hit")
            return t, "packet"
        if width >= 11 and all(x % 2048 in safe[phase] for x in states):
            return t, "lock"
        states = {tick(x | (b << width), c) % (1 << width)
                  for b in range(2) for x in states}
        low = min(states)
        different = 0
        for x in states:
            different |= x ^ low
        if different:
            shared = (different & -different).bit_length()-1
            width = min(width, shared+6)
            states = {x % (1 << width) for x in states}
    raise AssertionError("unresolved input")


def carrier():
    """Sweep the second data tap on the unmounted m=0 reference carrier."""
    j = 4
    base = launch(9, "11")-(1 << j)
    field = (32 << len(WALL)) | int(WALL, 2)
    if evolve(field, CADENCE) >> len(WALL) != 32:
        raise AssertionError("wrong header period")
    if evolve(field, CADENCE-1) >> (len(WALL)+1) != 31:
        raise AssertionError("wrong raw appendant bits")
    changed = field ^ evolve(field, CADENCE << (j+9))
    tap = changed.bit_length()-1
    if tap < 0:
        raise AssertionError("widen the moving suffix")
    x = evolve(field >> tap, CADENCE*base)
    for slot in range(1024):
        y = evolve(x, CADENCE << j)
        if not x & 1 and y & 1:
            return tap+1-len(WALL), slot
        x = y
    raise AssertionError("no rising edge")


def check():
    verify_safe()
    if len(list(crossing())) != 130 or gate(0) != (35, "lock") or gate(1) != (57, "packet"):
        raise AssertionError("gate")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="")
    parser.add_argument("--carrier", action="store_true")
    args = parser.parse_args()
    check()
    if args.carrier:
        print("reference tap and rising slot for m=0", carrier())
    report = dates(args.bits)
    print(report)
    for v in range(2):
        print("input", literal(args.bits, v))
        for index, time, tape in commands(args.bits, v, 4*len(args.bits)+3):
            print(f"{index:5d} {time:14d}  {tape!r}")
        print("first oscillator failure", report.contact+report.latency if v else "never")
