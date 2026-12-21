"""A period-58 receiver with a stationary, untimed first marker."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


CLOCK = "00012120202121212121212201220"
MODE = "0020212212121222020122021212202020202121212121212121212020"
DIVIDER = int(
    "65c9a728e9e311e83508befc2b0697e62ad9b501b64e2957c9cbf3d74d8b432519aa51292919891c"
    "5fa3483cd041107bc83d49674efba87c1503484bd9afc84335ac673ed426616c50b55c816788027d"
    "2b46d89611a79ea2fec147a64364d17215f1b67b96bb95b0d7c2cff6103c9f47d5560a422a98b2c2"
    "9b476bb0bdff4bef195ded56497b55f8a08ab5bf59930406e087fc852a4d5a0807cc8b3f5b92eb20"
    "a582656cec52905afdaa9d63efb1d4d846597a40357f1721e7fd8dadfaaf73f883a1a7e6129d8b06"
    "2988d3b64caa44ba4753437b2d10e7c5b5e0191c5e2d83238bc084ea2c8", 16,
)
CELL = 0x151228c6af13fec41218d45eb4003bdf35d733d1329533ad923df18154df0be806948d7b75
TAG = f"{0x2edb:014b}"
PERIOD = 58*293
LAG = 58


@cache
def phases(start, width, clock):
    """Bit zero faces the incoming pulse on the east. Return rows west to east."""
    state = start
    values = []
    for q in clock:
        values.append(f"{state:0{width}b}")
        state ^= (state << 1) | (state << 2) | ((1 << int(q))-1)
        state %= 1 << width
    assert state == start
    return tuple(values)


@cache
def west(phase):
    states = phases(CELL, 293, MODE)
    return "".join(states[(phase+9*k) % 58][::-1] for k in range(58))


def board(bits, fire=True):
    """Literal slots and a length-only receiver. Sites 0 and 1 are in the west stock."""
    word = binary(bits) + "00000"
    src = counter.board(word, fire)
    align = (-6-488*len(word)) % 58
    head = phases(DIVIDER, 1835, CLOCK*2)[align]
    return Row(head+src.data, 2, west((align+4) % 58), src.right)


def fill(bits, n):
    return binary(bits)+"0"*(-len(bits) % n)


def straight(bits, b=False):
    """70 copies align all counts with the single pair at 0,1."""
    return binary(bits)*70 + str(int(b)) + "0"*21


def double(bits):
    """Fixed absolute exterior phases and one width-independent readout table."""
    return fill(bits*2, 1015)


def wire(bits, b=False):
    return straight(fill(bits, 29), b)


def decode(width, position, bit):
    """Finite table for doubled words. 'width' counts bits before doubling."""
    return (3*position+27+58*(width % 35)+35*(bit == (position//2) % 2)) % 70


class Event(NamedTuple):
    time: int
    position: int
    value: int


class Reading(NamedTuple):
    engine: str
    event: Event | None
    short: int | None
    vertical: int | None


def predict(bits, extra=0):
    """Independent check only. The raw observer below never calls this."""
    k = bits.count("1")+extra
    arrival = 3892+488*len(bits)+58*(k//2)
    j = (arrival+71)//70
    return Event(arrival+223*j, 70*j-arrival-2, 1 ^ (k % 2) ^ (j % 2))


def first(tags, pairs, single):
    """The same pattern is tested every tick. The stationary pin version uses d=0."""
    for t, (tag, data) in enumerate(zip(tags, pairs)):
        i = tag.find(TAG)
        while i >= 0:
            if data[i:i+2] != "00":
                return Event(t, 0 if single else 69-i, int(data[i]))
            i = tag.find(TAG, i+1)
    return None


def observe(bits, fire=True, backend="auto", *, single=False, index=None, ticks=None):
    """Read the fixed interval, with an optional causal change to a generated zero."""
    row = board(bits, fire)
    if ticks is None:
        # This upper bound uses length only. It is absent from the detector.
        upper = 3892+517*len(bits)
        ticks = upper+223*((upper+71)//70)
    edit = None
    if index is not None:
        if not fire:
            raise ValueError("the causal edit needs a live board")
        t, pos = counter.event(bits, index)
        edit = (t, pos+5413+715*len(bits))
    width = 0 if single else 69
    windows = [p for t in range(ticks+1)
               for p in ((t, -307-width, 14+width), (t, -width, 2+width))]
    engine, raw = sample(row, windows, backend, flip=edit)
    tags, pairs = raw[::2], raw[1::2]
    event = first(tags, pairs, single)
    short = None if single else next((t for t in range(LAG, len(pairs))
        if pairs[t][-2:] != pairs[t-LAG][69-LAG:71-LAG]), None)
    vertical = next((t for t in range(PERIOD, len(pairs))
        if pairs[t][-2:] != pairs[t-PERIOD][-2:]), None)
    return Reading(engine, event, short, vertical)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--idle", action="store_true")
    parser.add_argument("--index", type=int, help="flip the generated zero at a slot")
    parser.add_argument("--twice", action="store_true", help="decode the tally modulo 70")
    args = parser.parse_args()
    if args.twice and args.index is not None:
        parser.error("use the original word for the intervention")
    bits = args.bits * (2 if args.twice else 1)
    reading = observe(bits, not args.idle, args.backend, index=args.index)
    print(reading)
    expected = None if args.idle else predict(bits, int(args.index is not None))
    if reading.event != expected:
        raise SystemExit("wrong first marker")
    if args.twice and reading.event is not None:
        e = reading.event
        value = decode(len(args.bits), e.position, e.value)
        print("tally modulo 70", value)
        if value != args.bits.count("1") % 70:
            raise SystemExit("wrong residue")


if __name__ == "__main__":
    main()
