"""Both bits in a Rule 30 register can change at each instruction.

A table of four digits gives the next state at inputs 00, 01, 10, 11.
The two digits of each output state are read from adjacent cells at
one tick. Every possible table takes exactly 504 ticks and 747 rays.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple import HISTORY, NEUTRAL
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Each tuple is the table, raw header and known chronological drive
# at the end of that header. These have exactly the Lean Gate.update order.
GATES = {
    "R": ("0123", 0x47F, "02012201"),
    "T": ("1302", 0xB8C, "12122201"),
    "C": ("2013", 0x1FF6, "20000121"),
    "M": ("1323", 0x14F, "00212220"),
}
EXAMPLES = {
    "keep": "0123", "swap": "0213",
    "flip-b": "2301", "flip-h": "1032",
    "xor-b": "0321", "xor-h": "0132",
    "and-b": "0103", "or-h": "0133",
    "clear-b": "0101", "set-h": "1133",
}
WEST = f"{NEUTRAL:020b}"[::-1]
BOOT = int(field("000000")[::-1], 2)
BRIDGE = int(field("00000")[::-1], 2)


def compiler():
    """Find one eight-generator word for each table independently of the input."""
    words = {"0123": ""}
    for _ in range(8):
        words = {"".join(GATES[g][0][int(i)] for i in old): path+g
                 for old, path in words.items() for g in "TCM"}
    if len(words) != 256:
        raise RuntimeError("incomplete two-bit instruction set")
    return words


WORDS = compiler()


def normalize(op):
    table = EXAMPLES.get(op, op)
    if table not in WORDS:
        raise ValueError(f"expected an instruction name or four base-four digits, got {op!r}")
    return table


def emit(builder, gate):
    _, word, prior = GATES[gate]
    builder.append(word, 13, prior[::-1])
    builder.append(BRIDGE, 70, HISTORY*4)


@lru_cache(maxsize=64)
def stock(tables: tuple[str, ...]):
    """Prepare only the program and common final read, with both input pins low."""
    builder = _Compiler()
    builder.append(0xBB, 8, "12")
    builder.append(BOOT, 84, HISTORY*5)
    for table in tables:
        emit(builder, "R")
        for gate in WORDS[table]:
            emit(builder, gate)
    emit(builder, "R")
    builder.append(0, -(16+builder.width) % 20, HISTORY[:2])
    target = masks(HISTORY*(builder.depth//12))
    for _ in range(builder.depth+1):
        if builder.planes == target:
            return builder.word, builder.width
        builder.append(NEUTRAL, 20, "")
    raise RuntimeError("failed to synchronize the western period")


def install(ops, pair="00"):
    if pair not in ("00", "01", "10", "11"):
        raise ValueError("expected the initial pair in binary")
    program, width = stock(tuple(map(normalize, ops)))
    b, h = map(int, pair)
    word = (program << 16) | HEAD[h] | (b << 18)
    return Row(f"{word:0{width+16}b}", -width-15, WEST)


def window(j):
    if j < 0:
        raise ValueError("negative stage")
    return 70+504*j, -41-243*j, 2


def read(row, count, *, backend="auto"):
    """One two-site sample per boundary. Program tables are unnecessary."""
    if count < 0:
        raise ValueError("negative program length")
    engine, raw = sample(row, [window(j) for j in range(count+1)], backend)
    return engine, tuple(x[::-1] for x in raw)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="*", default="xor-h xor-b swap and-b flip-b or-h clear-b flip-h".split())
    parser.add_argument("--pair", default="10", choices=["00", "01", "10", "11"])
    args = parser.parse_args()
    row = install(args.ops, args.pair)
    engine, states = read(row, len(args.ops))
    print(f"{engine}   patch {len(row.data)}   western period {len(row.left)}")
    print(" j   tick    site B   site H   BH    next        table    generators")
    for j, pair in enumerate(states):
        tick, left, _ = window(j)
        desc = ""
        if j < len(args.ops):
            op = args.ops[j]
            table = normalize(op)
            desc = f"    {op:10}  {table}     R{WORDS[table]}"
        print(f"{j:2} {tick:6} {left+1:9} {left:8}   {pair}{desc}")


if __name__ == "__main__":
    main()
