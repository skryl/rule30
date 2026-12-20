"""Dormant arithmetic records with a stationary first-word receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import command
from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import WEST
from research.general.lamp_stop.meter_beacon import listen
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def record(op, request):
    """Increasing physical order from the least positive to the most positive site."""
    if len(op) != 3 or request not in "01":
        raise ValueError("expected a digit instruction and one request bit")
    plate = 0xf8a3e28f8a3e28 ^ (int(request) << 45)
    return command(int(op[0]), int(op[1]), op[2])[::-1]+f"{plate:056b}"


def board(ops, requests, *, period=("00.",)):
    """Write the input slots nearest first. No search or arithmetic in this encoder."""
    words = [record(op, q) for op, q in zip(ops, binary(requests), strict=True)]
    tail = "".join(record(op, "0") for op in period)
    return Row("".join(words), 21, WEST, tail)


@dataclass(frozen=True)
class Contact:
    slot: int
    bit: int
    tick: int
    site: int


def model(ops, m, *, change=None):
    """Predict pulses and switch contacts independently of the Rule 30 installation."""
    c, pulses = 1, 0
    pins = []
    for k in range(m, -1, -1):
        if k < m:
            t = 12*pulses+6
            pins.append(Contact(k, 1-c, t, 20+856*(k+1)+t-2))
            if change == k:
                c ^= 1
            pulses += 3
        a, b, mode = ops[k]
        c, low = divmod(c+int(a)+int(b), 2)
        pulses += 45+low*{".": 0, "-": -1, "+": 1}[mode]
    return (42+30*pulses+10*c, c), pins


def check(ops, requests, *, backend="auto", change=None):
    """Inspect the first local word. In a diagnostic run, toggle just one generated cell."""
    ops = tuple(ops)
    row = board(ops, requests)
    m = requests.find("1")
    expected, pins = (None, []) if m < 0 else model(ops, m, change=change)
    flip = None
    if change is not None:
        if not 0 <= change < m:
            raise ValueError("the tap must be in a dormant slot after release")
        pin = next(p for p in pins if p.slot == change)
        flip = pin.tick, pin.site
    # The bound only limits this replay. Neither the board nor the listener needs it.
    limit = 52+30*49*len(ops)
    name, hit, _ = listen(row, limit, backend=backend, flip=flip)
    if hit != expected:
        raise AssertionError((hit, expected))
    if pins:
        _, cells = sample(row, [(p.tick, p.site, 1) for p in pins], backend, flip=flip)
        if list(map(int, cells)) != [p.bit for p in pins]:
            raise AssertionError((cells, pins))
    return name, hit, pins


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("ops", nargs="+", help="nearest digit first, executed from right to left")
    p.add_argument("--requests", required=True)
    p.add_argument("--change", type=int)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    name, hit, pins = check(args.ops, args.requests, backend=args.backend, change=args.change)
    print(name, "first (last tick, carry)", hit)
    for pin in pins:
        print(pin)


if __name__ == "__main__":
    main()
