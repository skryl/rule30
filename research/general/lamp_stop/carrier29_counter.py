"""Open-ended 29-tick register with one conditional charge per operand."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop.carrier29 import CLOCK, plates
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


SLOTS = ("01101101101101111", "00011110111101111")
WIDTH = 715
TRIGGER = 8


@cache
def slot(bit, p):
    """A literal slot in west-to-east order. p=0 denotes the launch phase."""
    chunks = []
    for c in SLOTS[bit]:
        chunks.append(plates(int(c))[(1+p) % 29])
        p += c == "0"
    return "".join(reversed(chunks))


def board(bits, fire=True):
    """Fixed exteriors and no sums of any operand values during loading."""
    bits = binary(bits)
    slots = [slot(int(b), (23+5*i) % 29) for i, b in enumerate(bits)]
    east = plates(1)[24]
    header = east[:9]+"0"+east[10:] if fire else east
    return Row("".join(reversed(slots))+header, -1-WIDTH*len(bits), "0", east)


def date(bits):
    return 6+488*len(bits)+29*bits.count("1")


def port(i):
    return 2+WIDTH*i


def event(bits, index):
    if index < 0 or index >= len(bits) or bits[index] != "0":
        raise ValueError("the intervention raises a generated zero")
    t = date(bits[:index])+156
    return t, t-port(index)-230


class Reading(NamedTuple):
    engine: str
    before: str
    data: str
    first: int | None
    marker: str


def observe(bits, fire=True, index=None, backend="auto"):
    """Use the actual two-site trit at each tick to locate the first break."""
    if index is not None and not fire:
        raise ValueError("an intervention needs the active board")
    edit = None if index is None else event(bits, index)
    n = port(len(bits))
    # The maximum run length is independent of the values in the operand word.
    limit = 6+517*len(bits)+4
    windows = [(t, t+1-n, 2) for t in range(limit)]
    pins = []
    for i in range(len(bits)):
        t = date(bits[:i])+29*int(index is not None and index < i)
        for u in (t, t+156):
            pins.append((u, u-port(i)-230, 1))
    ordered = sorted(windows + pins)
    engine, raw = sample(board(bits, fire), ordered, backend, flip=edit)
    values = dict(zip(ordered, raw))
    trits = "".join("2" if values[key][0] == "1" else values[key][1] for key in windows)
    first = next((t for t, c in enumerate(trits) if c != CLOCK[(24+5*len(bits)+t) % 29]), None)
    marker = "" if first is None else trits[first:first+4]
    # The native sampler records a site before applying an edit at that tick.
    return Reading(engine, "".join(values[x] for x in pins[::2]),
                   "".join(values[x] for x in pins[1::2]), first, marker)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="input bits in execution order")
    parser.add_argument("--raise-at", type=int, help="zero-based position of a zero to raise")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("dormant", observe(args.bits, False, backend=args.backend))
    print("active", observe(args.bits, backend=args.backend))
    if args.raise_at is not None:
        print("edited", observe(args.bits, index=args.raise_at, backend=args.backend))


if __name__ == "__main__":
    main()
