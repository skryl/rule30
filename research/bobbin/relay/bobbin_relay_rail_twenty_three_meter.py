"""A serial full adder with a pulse counter and a first-underflow bit.

Inputs use execution order, starting with the least significant digit.
+ adds the computed sum bit to the register, - subtracts it, . holds.
The two operands and the program occupy independent raw fields. The
fixed alarm schedule requires no knowledge of the count, sums or carry.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, LEFT, RIGHT, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CONTROL = {".": "10101011101000110", "-": "00011101110001110", "+": "10101110111010000"}
WIDTH = 800
TICKS = 540
DRIFT = WIDTH-TICKS


@lru_cache(maxsize=12)
def command(a: int, b: int, op: str) -> str:
    if a not in (0, 1) or b not in (0, 1) or op not in CONTROL:
        raise ValueError("expected two bits and one of + - .")
    return field(LEFT[a])+field(RIGHT[b])+field(CONTROL[op])


def encode(a: str, b: str, ops: str) -> str:
    return "".join(command(int(x), int(y), f) for x, y, f in zip(a, b, ops, strict=True))


def install(a: str, b: str, ops: str, carry=0, *, period=("0", "0", ".")) -> Row:
    """Install the finite operands, program, carry and periodic continuation once."""
    if carry not in (0, 1):
        raise ValueError("expected one initial carry bit")
    west = encode(*period)
    if not west:
        raise ValueError("empty continuation")
    patch = encode(a, b, ops)[::-1]+f"{HEAD[carry]:016b}"
    return Row(patch, 1-len(patch), west)


def pair(m: int, n: int) -> Row:
    """Fixed alternating controller. Only the left operand changes."""
    if min(m, n) < 0:
        raise ValueError("negative pair count")
    return install("10"*m+"01"*n, "00"*(m+n), "+-"*(m+n), period=("00", "00", "+-"))


def switch(m: int, carry: int) -> Row:
    """Only site -9 differs. Carry one suppresses the alarm indefinitely."""
    if m < 0:
        raise ValueError("negative pair count")
    return install("00"+"10"*m+"01"*(m+1), "0"*(4*m+4), "+-"*(2*m+2),
                   carry, period=("00", "00", "+-"))


def alarm(j: int):
    return TICKS*j+537, -279-DRIFT*j, 1


def first(row: Row, count: int, *, backend="auto"):
    """First high at the scheduled raw site in the first count instructions."""
    if count < 1:
        raise ValueError("expected at least one instruction")
    engine, data = sample(row, [alarm(j) for j in range(count)], backend)
    return engine, next((j for j, z in enumerate(data) if z == "1"), None)


@dataclass(frozen=True)
class Trace:
    registers: tuple[int, ...]
    carries: str
    sums: str
    alarms: str


def read(row: Row, count: int, *, backend="auto"):
    """Decode the pulses themselves up to the first underflow.

    At each stage the first high on a twelve-tick grid locates the
    marker. Sample all candidate windows on the same Rule 30 orbit.
    No expected answers or operand values enter this readout.
    """
    if count < 0:
        raise ValueError("negative count")
    windows = []
    for j in range(count+1):
        t, x = TICKS*j, -DRIFT*j
        for r in range(j+1):
            windows.append((t+12*r+9, x+12*r-7, 1))
            windows.append((t+12*r+6, x+12*r-9, 1))
            if j < count:
                windows.append((t+12*r+351, x+12*r-172, 1))
        if j < count:
            windows.append(alarm(j))
    windows.sort()
    engine, raw = sample(row, windows, backend)
    data = dict(zip(windows, raw, strict=True))
    regs, carries, sums, alarms = [], "", "", ""
    for j in range(count+1):
        t, x = TICKS*j, -DRIFT*j
        r = next(r for r in range(j+1) if data[t+12*r+9, x+12*r-7, 1] == "1")
        regs.append(r)
        carries += data[t+12*r+6, x+12*r-9, 1]
        if j == count:
            break
        sums += data[t+12*r+351, x+12*r-172, 1]
        alarms += data[alarm(j)]
        if alarms[-1] == "1":
            break
    return engine, Trace(tuple(regs), carries, sums, alarms)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--a", default="1011001011")
    parser.add_argument("--b", default="0110000110")
    parser.add_argument("--ops", default="+++.++----")
    parser.add_argument("--carry", type=int, choices=(0, 1), default=0)
    args = parser.parse_args()
    row = install(args.a, args.b, args.ops, args.carry)
    engine, trace = read(row, len(args.ops))
    print(f"{engine}   patch {len(row.data)}   western period {len(row.left)}")
    print(f"Instructions    {args.ops}")
    print(f"Live carry      {trace.carries}")
    print(f"Live sum        {trace.sums}")
    print(f"Underflow       {trace.alarms}")
    print("Pulse counts   ", *trace.registers)


if __name__ == "__main__":
    main()
