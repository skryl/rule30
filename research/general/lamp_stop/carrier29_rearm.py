"""Replay a composable period-29 count register with destructive tests."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_fan as fan
from research.general.lamp_stop import carrier29_index as index
from research.general.lamp_stop.carrier29 import CLOCK, plates
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def piece(code, phase=1, flip=0):
    chunks = []
    for c in code:
        chunks.append(plates(int(c))[phase % 29])
        phase += c == "0"
    field = "".join(reversed(chunks))
    return format(int(field, 2) ^ flip, f"0{len(field)}b")


# (Initial pattern in west-to-east order, output carrier phase, elapsed time)
STAGES = {
    "0": ((counter.slot(0, 0), 5, 488),),
    "1": ((counter.slot(1, 0), 5, 488),),
    "a": ((index.field(0, 0), 7, 718),),
    "b": ((index.field(1, 0), 7, 718),),
    "E": ((piece("011"), 1, 87), (piece("101100011110001111", 2, 19712), 8, 601)),
    "S": ((piece("011"), 1, 87), (piece("01111100011110001111", 2, 42), 8, 630)),
    "Z": ((piece("0111"), 1, 115), (piece("0101101111", 1, 66), 3, 287)),
    "P": ((piece("010000"), 5, 251), (piece("111011110001111", 25, 2304), 28, 436)),
}


@cache
def drive(phase, t):
    """Two eastern columns whose OR effects encode the common trit history."""
    word = [int(CLOCK[(1+phase+i) % 29]) for i in range(t)]
    return tuple(sum(int(c == digit) << i for i, c in enumerate(word))
                 for digit in (1, 2))


def preload(phase, t, payload):
    """Recover the earlier rays by parallel suffix XORs over time.

    At each ray the initial cell plus all previous columns determine all
    later cells. Each column is an integer with bit zero the earliest.
    """
    return preload_columns(drive(phase % 29, t), t, payload) if payload else ""


def preload_columns(columns, t, payload):
    """Rewind a western payload from two known eastern bit columns."""
    if t == 0:
        return payload
    a, b = columns
    mask = (1 << t)-1
    shifts = [1 << i for i in range(t.bit_length())]
    data = bytearray(len(payload))
    for i in range(len(payload)-1, -1, -1):
        x = a | b
        for s in shifts:
            x ^= x >> s
        if payload[i] == "1":
            x ^= mask
        data[i] = 48 + (x & 1)
        a, b = b, x
    return data.decode("ascii")


def check(script):
    if set(script) - STAGES.keys():
        raise ValueError("use 0/1 for add, a/b for read, P/Z for positive/zero, E for one, S for swap")


@cache
def program(size, script):
    """Installation uses the input length and script only."""
    check(script)
    payload = ""
    for op in reversed(script):
        for field, phase, ticks in reversed(STAGES[op]):
            payload = preload(phase, ticks, payload)+field
    return preload(23+5*size, 6+488*size, payload)


def board(bits, script):
    src = counter.board(bits)
    patch = program(len(bits), script)
    return Row(patch+src.data, src.start-len(patch), src.left, src.right)


def execute(bits, script):
    """Independent reference. The physical row and sample windows ignore this."""
    check(script)
    h = binary(bits).count("1")
    yield h
    for op in script:
        if op in "01":
            h += int(op)
        elif op == "P":
            h = int(h > 0)
        elif op == "S":
            h = (0, 2, 1)[min(h, 2)]
        elif op == "E":
            h = int(h == 1)
        elif op == "Z":
            h = int(h == 0)
        yield h


def schedule(size, script):
    check(script)
    t, n = 6+488*size, 2+715*size
    yield t, n
    for op in script:
        for field, _, ticks in STAGES[op]:
            t += ticks
            n += len(field)
        yield t, n


class Trace(NamedTuple):
    engine: str
    registers: tuple[int, ...]
    flags: str
    reads: tuple[str, ...]


def observe(bits, script, *, index=None, backend="auto"):
    """Measure each count at 29-tick intervals up to a length-only bound."""
    src = board(bits, script)
    dates = tuple(schedule(len(bits), script))
    limit = len(bits)+len(script)+1
    panels = [[(t+29*j, t+29*j+1-n, 1) for j in range(limit)]
              for t, n in dates]
    flags, reads = {}, []
    for i, (op, (t, n)) in enumerate(zip(script, dates)):
        if op in "01":
            flags[i] = t+156, t+156-n-230, 1
        if op in "ab":
            reads.append(fan.patch(t, n))
    edit = None
    if index is not None:
        if index not in flags or script[index] != "0":
            raise ValueError("the causal intervention uses an add-zero command")
        edit = flags[index][:2]
    windows = sorted(set(flags.values()).union(*panels, *reads))
    engine, data = sample(src, windows, backend, flip=edit)
    raw = dict(zip(windows, data))
    read = lambda p: "".join(raw[w] for w in p)
    registers = tuple(read(p).index("1") for p in panels)
    return Trace(engine, registers, read(flags.values()), tuple(map(read, reads)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("script", help="0/1 add, a/b read, P positive, Z zero, E one, S swap")
    parser.add_argument("--raise-at", type=int, help="script index of a low generated add-zero flag")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    natural = observe(args.bits, args.script, backend=args.backend)
    print("Ordinary", natural)
    if tuple(execute(args.bits, args.script)) != natural.registers:
        raise SystemExit("register mismatch")
    if args.raise_at is not None:
        print("Edited", observe(args.bits, args.script, index=args.raise_at, backend=args.backend))


if __name__ == "__main__":
    main()
