"""A physical countdown gates an XOR on each visit, including the last one.

The initial row has a three-bit waiting register BDC. Each four-cell
output is read directly, including the active flag used by the gate.
A separate diagnostic can flip this flag three ticks before a read.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import (
    HEAD, RESTORE, field, record,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


GAIN = "0100100000"


def tape(prefix, bdc):
    if len(binary(bdc)) != 3:
        raise ValueError("expected B,D,C in three binary digits")
    header = f"{0x2DA8:020b}"[::-1] + "0" + bdc
    return Row((prefix+header)[::-1], 1-len(prefix)-len(header))


def direct(count, bdc="101"):
    """Write count copies of the 152-ray word to set the number of active visits."""
    if count < 0:
        raise ValueError("negative visit count")
    return tape(f"{HEAD[0]:016b}"[::-1]+field(RESTORE)*count, bdc)


def computed(m, huv, bdc):
    """Carry from adding h,u,v controls the final visit with no observation."""
    if m < 1 or len(binary(huv)) != 3:
        raise ValueError("expected a positive delay parameter and three binary adder inputs")
    h, u, v = map(int, huv)
    prefix = (f"{HEAD[h]:016b}"[::-1] + record(u, v) + field(GAIN)*(8*m)
              + record(0, 0) + field("0"*8))
    return tape(prefix, bdc)


def gate(j, n):
    if j < 0:
        raise ValueError("negative visit index")
    return 96*j+18, 96*j-n-2


@dataclass(frozen=True)
class Visit:
    at: int
    site: int
    active: str
    outputs: str


def visits(row, n, last, *, edit=None, backend="auto"):
    """The runner receives no expected bits or timer value."""
    if last < 0 or edit is not None and not 0 <= edit <= last:
        raise ValueError("invalid sample or diagnostic visit")
    windows = []
    for j in range(last+1):
        t, x = gate(j, n)
        windows.extend([(t, x, 1), (t+3, x, 4)])
    flip = None if edit is None else gate(edit, n)
    engine, raw = sample(row, windows, backend, flip=flip)
    return engine, tuple(Visit(*gate(j, n), raw[2*j], raw[2*j+1][::-1])
                         for j in range(last+1))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=2)
    parser.add_argument("--inputs", default="110", help="full-adder input bits H,U,V")
    parser.add_argument("--register", default="100", help="initial register bits B,D,C")
    parser.add_argument("--direct", type=int, help="use this many visits in place of the adder")
    parser.add_argument("--flip", action="store_true", help="also diagnose the last displayed visit")
    args = parser.parse_args()
    if args.direct is None:
        m = args.delay
        row = computed(m, args.inputs, args.register)
        n = 1448+1216*m
        last = 10+8*m
        print(f"Carry at tick 450 and site −225 is {sample(row, [(450, -225, 1)])[1][0]}")
    else:
        last = args.direct
        n = 16+152*last
        row = direct(last, args.register)
    engine, records = visits(row, n, last)
    print(f"{engine}   patch {len(row.data)}   port {n}")
    print(" j   tick    site     A   A B A^D C'")
    for j, event in enumerate(records):
        print(f"{j:2} {event.at:6} {event.site:7}     {event.active}   {' '.join(event.outputs)}")
    if args.flip:
        _, diagnostic = visits(row, n, last, edit=last)
        print(f"Final gate after one diagnostic flip   {diagnostic[-1].outputs}")


if __name__ == "__main__":
    main()
