"""Continuously test both zero-test alarms at fixed Rule 30 sites."""
import argparse

from research.general.polynomials.polynomial import parse, slot
from research.general.packets.relay import packed
from research.general.trit_latch.trit_latch import left, previous
from research.general.weighted.weighted import product, reference
from research.general.zero.zero_test import H, GUARD, TRIT, drive, wire


def assemble(program, periods):
    """Build only the cells inside the detector cone, without running the test."""
    count = len(program)
    cycles = slot(count)+1
    handoff = 384*cycles+36
    first = handoff+21
    end = first+17*periods
    # At the handoff the receive tape is the same as for zero trit packets.
    width = end+7-handoff
    size = (width+7)//8
    data = packed(left(0, 8*size)).to_bytes(size, "little")
    controls = drive()
    for t in reversed(range(handoff)):
        data = previous(data, controls[t % 384])
    receiver = format(int.from_bytes(data, "little"), f"0{8*size}b")[-width:]
    instructions = program*3+"B"+" "*(32*cycles-(54*count+18))
    payload = H+GUARD+wire(instructions)+TRIT.states[1]
    # The first site of receiver is -end-6. Beyond the right payload are zeros.
    x = packed((receiver+payload)[:2*end+8])
    extent = 3320+143*handoff
    return x, first, end, extent+len(payload)


def replay(program, periods=4):
    x, first, end, cells = assemble(program, periods)
    hits = []
    for t in range(end+1):
        sample = (x >> (end-t)) & 255
        if sample & 127 == 0x54:
            hits.append((t, sample >> 7))
        x ^= (x >> 1) | (x >> 2)
    state, delay = reference(program)
    assert state == 1 and delay >= 0
    expected = [(t, int(delay != 0)) for t in range(first, end+1, 17)]
    assert hits == expected, (hits, expected)
    return {"patch_cells": cells, "last_tick": end, "reports": hits}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("expression", help='polynomial, e.g. "x*y-z", or "count"')
    p.add_argument("values", nargs="*", help="assignments x=+- or one sign word for count")
    p.add_argument("--periods", type=int, default=4)
    args = p.parse_args()
    if args.periods < 0:
        p.error("periods must be nonnegative")
    try:
        if args.expression == "count":
            word, = args.values
            program = product(word, word)
        else:
            bindings = dict(item.split("=", 1) for item in args.values)
            program = parse(args.expression).squared().program(bindings)
    except (KeyError, SyntaxError, ValueError) as exc:
        p.error(str(exc))
    print(replay(program, args.periods))


if __name__ == "__main__":
    main()
