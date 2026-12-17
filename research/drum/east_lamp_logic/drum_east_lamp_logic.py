"""Synthesize an active three-input write using a Pitch lamp and a fresh pin."""

from argparse import ArgumentParser
from functools import lru_cache

from research.drum.east_lamp.drum_east_lamp import COPY, replay


@lru_cache(maxsize=1)
def pair_programs():
    """Map each pair of binary functions to a three-gate Lamp program."""
    states = {(12, 10): ()}
    for _ in range(3):
        targets = {}
        for (u, v), path in states.items():
            for gate in range(16):
                w = 0
                for i in range(4):
                    k = 2*((u >> i) & 1) + ((v >> i) & 1)
                    w |= ((gate >> k) & 1) << i
                targets.setdefault((v, w), path+(gate,))
        states = targets
    if len(states) != 256:
        raise AssertionError("missing state maps")
    return states


def plan(table):
    if table not in range(256):
        raise ValueError("expected an eight-bit table")
    low = sum(((table >> (2*i)) & 1) << i for i in range(4))
    high = sum(((table >> (2*i+1)) & 1) << i for i in range(4))
    return pair_programs()[low, low ^ high]


def program(table, c):
    if c not in (0, 1):
        raise ValueError("expected a bit")
    return plan(table)+("UV"[c],)


def evaluate(table, a, b, c):
    return (table >> (4*a+2*b+c)) & 1


def check(table, a, b, c, waits=(), backend="auto", right="0", *, lamp=False, pin=False):
    """Run all four slots, then observe both members on subsequent lamps."""
    if waits and len(waits) != 4:
        raise ValueError("one pause count for each of the four slots")
    code = program(table, c)
    name, lamps, ports, states = replay(a, b, 6, backend, right, program=code+(COPY, COPY),
                                       waits=tuple(waits)+(0, 0) if waits else (),
                                       lamps=(0,) if lamp else (), pins=(3,) if pin else ())
    result = evaluate(table, a ^ lamp, b, c ^ pin)
    other = evaluate(table, a ^ lamp, b, 0) ^ evaluate(table, a ^ lamp, b, 1)
    if states[4] != (other, result) or lamps[4:] != f"{other}{result}" or int(ports[3]) != result:
        raise AssertionError((table, code, a, b, c, lamp, pin, lamps, ports))
    return name, "".join(x if isinstance(x, str) else f"{x:x}" for x in code), lamps, ports, states[4]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", type=lambda s: int(s, 16), help="two hex digits")
    parser.add_argument("inputs", help="three bits in A, B, C order")
    parser.add_argument("--lamp", action="store_true")
    parser.add_argument("--pin", action="store_true")
    parser.add_argument("--waits", nargs=4, type=int, default=())
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(args.inputs) != 3 or set(args.inputs)-set("01"):
        parser.error("supply exactly three binary digits")
    print("backend, four instructions, lamp and port traces, returned pair")
    print(check(args.table, *map(int, args.inputs), args.waits, args.backend,
                lamp=args.lamp, pin=args.pin))
