"""Route one nonlinear write through two different three-cell configurations."""

from argparse import ArgumentParser

from research.general.grid_revisit import grid_revisit_receiver as receiver
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def install(a, b, c, j, h, m):
    if j not in (0, 1):
        raise ValueError("J must be binary")
    row = receiver.install(a, b, c, h, m, 0)
    return Row(str(int(j)) + row.data, -550)


def replay(a, b, c, j, h, m, *, controller=False, center=False, backend="auto"):
    row = install(a, b, c, j, h, m)
    windows = [(155, 0, 1), (375, 0, 1), (507, -43, 3), (508, -42, 1)]
    flips = [(t, i) for t, i, enabled in ((155, 0, controller), (507, -42, center)) if enabled]
    engine, bits = sample(row, windows, backend, flips=flips)
    e = ((a | b) ^ int(controller)) & c
    before = (j, 1-h, e) if m else (j ^ h, h ^ e, 1-e)
    after = (1 ^ j ^ (h & (1-e))) ^ int(center and m != e)
    expected = [str(int(a | b)), str(int(e)), "".join(str(int(v)) for v in before), str(after)]
    if bits != expected:
        raise AssertionError((expected, bits))
    return engine, tuple(bits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in "abcjhm":
        parser.add_argument(name, type=int, choices=(0, 1))
    parser.add_argument("--controller", action="store_true", help="flip site 0 after tick 155")
    parser.add_argument("--center", action="store_true", help="flip site -42 after tick 507")
    args = parser.parse_args()
    engine, values = replay(args.a, args.b, args.c, args.j, args.h, args.m,
                            controller=args.controller, center=args.center)
    print(engine, "diagnostic" if args.controller or args.center else "ordinary orbit")
    print(f"site 0 at ticks 155 and 375 reads {values[0]} then {values[1]}")
    print(f"sites -43 through -41 at tick 507 read {values[2]}")
    print(f"site -42 at tick 508 reads {values[3]}")
