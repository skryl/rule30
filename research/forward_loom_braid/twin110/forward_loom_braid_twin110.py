"""Two live data cells. Reuse both as inputs to Rule 110 or a logic gate."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.chain110.forward_loom_braid_chain110 import latch
from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

MIDDLE = 7673154
LOGIC = {"AND": 12241524, "NAND": 12241622}
LAST = {
    "COPY": (97102713, 121400185),
    "NOT": (97102752, 121400224),
    "OR": (88648790, 128046513),
    "NOR": (88648857, 128046439),
}


def station(pair):
    a, b = map(int, binary(pair))
    return word(16+2048*a+128*b, 12)


def commands(op):
    if op in LOGIC:
        return ((24, 16, LOGIC[op]),)
    if op[:-1] in LAST and op[-1] in "01":
        return (23, 13, MIDDLE), (28, 19, LAST[op[:-1]][int(op[-1])])
    raise ValueError(f"invalid instruction {op!r}")


def board(pair, program, *, target="", east="", right="0", backend="auto"):
    """Install the two initial data bits and commands. No outputs are precomputed."""
    y = width = ticks = 0
    for op in program:
        for w, t, q in commands(op):
            y = _evolve((y << w) | q, t)
            width += w
            ticks += t
    tape = binary(target)
    if width:
        tape = preload(tape+word(y, width), ticks, (0,), backend)
    return Row(tape+station(pair)+binary(east), -len(tape), right=right)


@dataclass(frozen=True)
class Turn:
    tick: int
    origin: int
    op: str
    before: str
    inputs: str
    outputs: str


@dataclass(frozen=True)
class Trace:
    backend: str
    turns: tuple[Turn, ...]
    final: str


def result(op, inputs):
    if op in LOGIC:
        a, b = map(int, inputs)
        return f"{b}{(a & b) ^ (op == 'NAND')}"
    a, b, c = map(int, inputs)
    merge = op[:-1] in ("OR", "NOR")
    invert = op[:-1] in ("NOT", "NOR")
    return f"{rule110(a, b, c)}{((b & merge) | c) ^ invert}"


def replay(pair, program, *, replace=None, target="", east="", right="0", backend="auto"):
    """Sample the actual cells. Optional substitutions are diagnostic flips."""
    program = tuple(program)
    row = board(pair, program, target=target, east=east, right=right, backend=backend)
    replace = {} if replace is None else replace
    for i, chars in replace.items():
        if i not in range(len(program)) or set(chars)-set("-01"):
            raise ValueError("select an instruction and pin assignments")
        if len(chars) != (2 if program[i] in LOGIC else 3):
            raise ValueError("assign AB for logic, ABC for Rule 110")
    t = j = 0
    turns, windows, flips, expected = [], [], [], []
    for i, op in enumerate(program):
        first, *rest = commands(op)
        w, _, q = first
        windows.append((t, j-w, w+12))
        expected.append(word(q, w)+station(pair))
        prior = pair+(op[-1] if rest else "")
        sites = ((t, j+11), (t, j+7), (t+20, j-6))
        chosen = replace.get(i, "-"*len(prior))
        flips.extend(site for x, v, site in zip(prior, chosen, sites) if v not in ("-", x))
        actual = "".join(x if v == "-" else v for x, v in zip(prior, chosen))
        if rest:
            windows.extend(((t+13, j-38, 43), (t+20, j-6, 1)))
            expected.extend((word(rest[0][2], 28)+latch(*map(int, actual[:2])), op[-1]))
        pair = result(op, actual)
        turns.append(Turn(t, j, op, prior, actual, pair))
        t += 32 if rest else 16
        j -= 19 if rest else 8
    windows.append((t, j-len(target), len(target)+12))
    expected.append(target+station(pair))
    name, cells = sample(row, windows, backend=backend, flips=flips)
    for window, got, want in zip(windows, cells, expected, strict=True):
        if got != want:
            raise AssertionError((window, got, want))
    return Trace(name, tuple(turns), pair)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", nargs="?", default="00")
    parser.add_argument("program", nargs="*", default=["NAND", "NAND", "NOR1"])
    parser.add_argument("--replace", help="replace AB or ABC, e.g. 0-1")
    parser.add_argument("--index", type=int, default=0)
    args = parser.parse_args()
    replace = None if args.replace is None else {args.index: args.replace}
    print(replay(args.pair, args.program, replace=replace))


if __name__ == "__main__":
    main()
