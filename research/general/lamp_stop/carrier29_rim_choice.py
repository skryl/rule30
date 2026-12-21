"""Send the result of a period-29 program to the fixed first-arrival sensor."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_rearm as reg
from research.general.lamp_stop import carrier29_rim as rim
from research.general.lamp_stop import carrier29_sense as sense
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


class Layout(NamedTuple):
    row: Row
    pin: tuple[int, int] | None
    end: int


class Reception(NamedTuple):
    engine: str
    decision: int | None
    event: rim.Event | None


def distance(t):
    guard = 3*((t+84)//85)
    return guard+1+(93+43*t+139*guard) % 140


def deadline(t, k=0):
    m = distance(t)
    base = t+3886+223*m
    assert (base+2) % 70 == 0
    return base+223*((base+2)//70)+8497*k


def terminator(m):
    """A prefix of m complete plates. The remaining period is installed separately."""
    wave = rim.west(0)
    prefix = (wave*((m+57)//58))[:293*m][::-1]
    head = rim.phases(rim.DIVIDER, 1835, rim.CLOCK*2)[54]
    pads = "".join(counter.slot(0, 5*j) for j in reversed(range(5)))
    return prefix+head+pads


def mount(script, payload):
    reg.check(script)
    for op in reversed(script):
        for field, phase, ticks in reversed(reg.STAGES[op]):
            payload = reg.preload(phase, ticks, payload)+field
    return payload


@cache
def patch(size, script, banks, invert):
    """A program suffix shared by all starting words of this length."""
    t, n = tuple(reg.schedule(size, script))[-1]
    pin = None
    if banks is not None:
        cells = len(banks.pairs())
        pin = (t+68, n+97)
        t += 402+2839*cells
        n += 551+3918*cells
    check = "Z" if invert else "P"
    for field, _, ticks in reg.STAGES[check]:
        t += ticks
        n += len(field)
    m = distance(t)
    payload = mount(check, terminator(m))
    if banks is not None:
        payload = sense.setup(banks, payload)
    payload = mount(script, payload)
    payload = reg.preload(23+5*size, 6+488*size, payload)
    aperture = n+5410+293*m
    assert len(payload)+counter.port(size) == aperture
    if pin is not None:
        pin = pin[0], aperture+1+pin[0]-pin[1]
    return payload, rim.west((9*m-t) % 58), pin, deadline(t)


def board(bits, script="", banks=None, invert=False):
    src = counter.board(binary(bits))
    payload, west, pin, end = patch(len(bits), script, banks, invert)
    return Layout(Row(payload+src.data, 2, west, src.right), pin, end)


def observe(bits, script="", banks=None, invert=False, *, edit=False, backend="auto"):
    """Run once and check the untimed tag at every tick, including startup."""
    row, pin, end = board(bits, script, banks, invert)
    if edit and pin is None:
        raise ValueError("the edit requires a bank decision")
    windows = [p for t in range(end+1) for p in ((t, -307, 14), (t, 0, 2))]
    if pin is not None:
        index = 2*pin[0]
        windows.insert(index, (*pin, 1))
    engine, raw = sample(row, windows, backend, flip=pin if edit else None)
    decision = None if pin is None else int(raw.pop(index))
    return Reception(engine, decision, rim.first(raw[::2], raw[1::2], True))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("script", nargs="?", default="")
    parser.add_argument("--banks", help="two equal length words POSITIVE,ZERO")
    parser.add_argument("--invert", action="store_true")
    parser.add_argument("--edit", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    banks = Banks(*args.banks.split(",")) if args.banks is not None else None
    got = observe(args.bits, args.script, banks, args.invert, edit=args.edit, backend=args.backend)
    print(got)
    # No computed values enter board construction or the observation interval.
    sign = tuple(reg.execute(args.bits, args.script))[-1] > 0
    if banks is not None:
        if got.decision != sign:
            raise SystemExit("wrong incoming sign")
        sign = "1" in (banks.positive if sign ^ args.edit else banks.zero)
    if got.event is None or got.event.value != sign ^ args.invert:
        raise SystemExit("wrong output")


if __name__ == "__main__":
    main()
