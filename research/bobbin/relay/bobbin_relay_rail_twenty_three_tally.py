"""Signed unit updates with independently writable operand sites in Rule 30.

Positive slots add one bit, negative slots subtract one bit. One
moving sample three ticks before the boundary detects the first
underflow. An optional second grid recovers the full signed result
even after underflow. No edits are made in the default replay.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_write import CODE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

FINISH = {"+": "100010010101010000", "-": "010000001011100010"}
WIDTH = 336
TICKS = 228
BLOCK = {(m, str(a)): field("0")+f"{code:034b}"[::-1]+field(finish)
         for m, finish in FINISH.items() for a, code in enumerate(CODE)}


def encode(signs: str, bits: str):
    if set(signs)-{"+", "-"} or set(bits)-{"0", "1"}:
        raise ValueError("expected signs and binary data")
    return "".join(BLOCK[key] for key in zip(signs, bits, strict=True))


def install(signs: str, bits: str, carry=0, *, period=("+-", "00")) -> Row:
    """Execution order from left to right in the supplied strings."""
    if carry not in (0, 1):
        raise ValueError("expected a one-bit initial value")
    patch = encode(signs, bits)[::-1]+f"{HEAD[carry]:016b}"
    west = encode(*period)
    if not west:
        raise ValueError("empty period")
    return Row(patch, 1-len(patch), west)


def alternating(bits: str, carry=0) -> Row:
    """Fixed alternating signs with only the operand sites variable at tick 8."""
    signs = ("+-"*((len(bits)+1)//2))[:len(bits)]
    return install(signs, bits, carry, period=("-+" if len(bits) % 2 else "+-", "00"))


def pending(j: int, visit=0):
    if min(j, visit) < 0:
        raise ValueError("negative slot or visit")
    t = 12*visit+8
    return t, t-47-WIDTH*j


def alarm(j: int):
    if j < 0:
        raise ValueError("negative slot")
    return TICKS*j+225, -127-108*j, 1


def first(row: Row, count: int, *, backend="auto", flips=()):
    """One raw sample per slot, with no count or carry decoding."""
    if count < 1:
        raise ValueError("expected a positive count")
    engine, flags = sample(row, [alarm(j) for j in range(count)], backend, flips=flips)
    return engine, next((j for j, z in enumerate(flags) if z == "1"), None)


@dataclass(frozen=True)
class Trace:
    bits: str
    values: tuple[int, ...]
    visits: tuple[int, ...]


def _grid(j: int, i: int):
    t = 12*i
    port = 16+WIDTH*j
    return (t+9, t+9-port), (t+6, t+7-port), pending(j, i)


def _indices(j: int):
    return range((37*j)//2, (39*j+1)//2+1)


def read(row: Row, count: int, *, backend="auto", flips=()):
    """Read the signed value at every step, including all negative states.

    The rectangular bounds depend only on the requested horizon.
    At the terminal visit the sampled operand precedes any edits
    requested for that same tick.
    """
    if count < 0:
        raise ValueError("negative horizon")
    keys = sorted(key for j in range(count+1) for i in _indices(j) for key in _grid(j, i))
    engine, raw = sample(row, [(t, site, 1) for t, site in keys], backend, flips=flips)
    cells = dict(zip(keys, raw, strict=True))
    bits, values, visits = [], [], []
    for j in range(count+1):
        for i in _indices(j):
            contact, carry, pin = _grid(j, i)
            if cells[contact] == "1":
                values.append(2*i+int(cells[carry])-38*j)
                visits.append(i)
                if j < count:
                    bits.append("1" if cells[pin] == "0" else "0")
                break
        else:
            raise ValueError("missing marker on scheduled grid")
    return engine, Trace("".join(bits), tuple(values), tuple(visits))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="101001010101101010")
    parser.add_argument("--carry", choices=(0, 1), type=int, default=0)
    parser.add_argument("--flip", type=int, help="separate diagnostic at tick 8")
    args = parser.parse_args()
    row = alternating(args.bits, args.carry)
    count = len(args.bits)
    if not count:
        parser.error("expected at least one bit")
    flips = []
    if args.flip is not None:
        if args.flip not in range(count):
            parser.error("diagnostic slot outside the requested horizon")
        flips.append(pending(args.flip))
    print("signs", ("+-"*count)[:count])
    for trial in ([[], flips] if flips else [[]]):
        engine, trace = read(row, count, flips=trial)
        print("diagnostic" if trial else "ordinary", engine, trace)
        print("first underflow", first(row, count, flips=trial)[1])


if __name__ == "__main__":
    main()
