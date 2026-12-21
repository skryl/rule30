"""Three writable states, two positive inputs and one score bit per step.

A rule has four triples in input order 00, 10, 01, 11. Each triple gives
the actions on A, B and C. Its digits 0..2 stand for A..C, and adding 3
increments the running pulse count. Source states are never supplied
again after the initial seed. The reader is external.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_quartet as quartet
from research.bobbin.relay import bobbin_relay_rail_twin_quartet_binary as binary
from research.general.lamp_stop.quint_digit import traces
from research.general.rule30.rule30 import Row

SPAN = 640785
TICKS = 479460
FOLDS = ("TTSTTTMTTSTS", "CSTMCS")
# Even permutations and twelve-slot positive words, in order 00, 10, 01, 11.
CORNERS = (
    ((0, 1, 2, 3), "110101111100", "110101111100", "110101111100", "110101111100"),
    ((0, 2, 3, 1), "110YX1Y111X0", "10YX00Y01X00", "10XY00X01Y00", "10X01YX00Y00"),
    ((0, 3, 1, 2), "101Y1XY001X0", "110XY1X01Y00", "110YX1Y01X00", "0YX010001YX0"),
    ((1, 0, 3, 2), "YY0YXY1Y1YX0", "YX0XY1X0X100", "XY0YX1Y0Y100", "0Y0Y00XY0YX0"),
    ((1, 2, 0, 3), "110YXXY1X1X0", "X1YX10Y01100", "X10Y1XY01100", "01YX10Y0110X"),
    ((1, 3, 2, 0), "X100YX001Y00", "YX1YX010YY00", "X10Y01YYXY00", "0Y0XY0X0YYXX"),
    ((2, 0, 1, 3), "YXXYX01111X0", "X10Y00XY0100", "Y10X00YX0100", "Y10X1Y00110X"),
    ((2, 1, 3, 0), "Y10YXYY111X0", "XY0Y0XXYXY00", "XYXYY0X0XY00", "Y10XY1X0YYXX"),
    ((2, 3, 0, 1), "YXY1X0YXY1X0", "XY0XYXX0YY00", "1Y0Y1XY0YX00", "Y10001YXY0YX"),
    ((3, 0, 2, 1), "YX1YX0101100", "1X1YX0101Y00", "1Y1XY0101X00", "0X00YXX0Y0X0"),
    ((3, 1, 0, 2), "1Y01XY1YY1X0", "Y10XY1X0YY00", "X10YX1Y0XX00", "1YX10Y1111X0"),
    ((3, 2, 1, 0), "X1YX101XY1X0", "YX0XYYX0XY00", "XY0YXXY0YX00", "0XYX10001XYX"),
)


@lru_cache(maxsize=1)
def solutions():
    """Search all five-fold actions, retaining one word per image."""
    paths = {(0, 1, 2): ()}
    for active in (1, 0, 1, 0, 1):
        step = {}
        for state, prefix in paths.items():
            for k, (perm, *_) in enumerate(CORNERS):
                out = tuple(min(2, perm[x % 3])+3*(x//3 + active*(perm[x % 3] == 3))
                            for x in state)
                if max(out) < 6:
                    step[out] = prefix+(k,)
        paths = step
    assert len(paths) == 216
    return paths


def parse(text):
    """Read a rule as twelve digits in the range 0 through 5."""
    if len(text) != 12 or set(text)-set("012345"):
        raise ValueError("expected twelve digits in the range 0 through 5")
    return tuple(tuple(map(int, text[k:k+3])) for k in range(0, 12, 3))


def controls(rule):
    paths = [solutions()[entry] for entry in rule]
    for k, active in enumerate((1, 0, 1, 0, 1)):
        contacts = "".join(CORNERS[paths[p][k]][1+p] for p in range(4))
        yield contacts, FOLDS[active]


def record(rule, x, y):
    """A single physical word in increasing site order."""
    if len(rule) != 4 or x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected four triples and two bits")
    wires = str.maketrans("XY", f"{int(x)}{int(y)}")
    fields = []
    for contacts, fold in controls(rule):
        fields.extend(binary.literal(b) for b in contacts.translate(wires))
        suffix, end = quartet._pack(fold, 6)
        assert end % 15 == 6
        fields.append(suffix)
    data = "".join(reversed(fields))
    assert len(data) == SPAN
    return data


def initial(seed, instructions, repeat=None):
    """Append the finite field to a swap wall or a fixed repeated three-state action."""
    if seed not in (0, 1, 2):
        raise ValueError("expected initial state 0, 1 or 2")
    source = quartet.initial("", seed//2, seed % 2)
    data = "".join(record(*op) for op in reversed(instructions))+source.data
    stock = source.left if repeat is None else record((repeat,)*4, 0, 0)[::-1]
    return Row(data, 1-len(data), stock, "0")


def observe(row, length, *, backend="auto"):
    if length < 0:
        raise ValueError("expected a nonnegative instruction count")
    windows = [(891+TICKS*k, 1223+SPAN*k) for k in range(length+1)]
    engine, raw = traces(row, windows, 28+15*length, backend=backend)
    return engine, [quartet.decode(t) for t in raw]


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("seed", type=int, choices=(0, 1, 2))
    cli.add_argument("rules", nargs="+", help="twelve digits followed by the two operand bits")
    cli.add_argument("--repeat", help="one fixed three-digit action for the west background")
    cli.add_argument("--rounds", type=int, default=0, help="visits after entering that background")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    script = [(parse(op[:-2]), int(op[-2]), int(op[-1])) for op in args.rules]
    if args.rounds < 0 or (args.rounds and not args.repeat):
        cli.error("extra visits require a repeated action and a nonnegative count")
    repeat = None if args.repeat is None else parse(args.repeat*4)[0]
    row = initial(args.seed, script, repeat)
    engine, values = observe(row, len(script)+args.rounds, backend=args.backend)
    print(engine, "width", len(row.data), "visits", values)


if __name__ == "__main__":
    main()
