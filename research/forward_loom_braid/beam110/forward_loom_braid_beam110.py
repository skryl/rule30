"""A three-cell queue and Rule 110 gate. Four input bits enable a one-tick producer."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

OPS = {
    "SHIFT": (835508680, 835508683),
    "NOT": (994189560, 994189562),
    "AND": (2497794, 2497793),
    "NAND": (2576821, 2576823),
    "RULE": (1034054666, 1034054665),
}


def command(op):
    if op[:-1] not in OPS or op[-1] not in "01":
        raise ValueError("supply an opcode followed by the new tail bit")
    return OPS[op[:-1]][int(op[-1])]


def station(bits):
    a, b, c = map(int, binary(bits))
    return word(16+2048*a+128*b+2*c, 12)


def produced(bits):
    if len(bits) == 3:
        return binary(bits)
    u, v, b, c = map(int, binary(bits))
    return f"{1-(u | v)}{1-b}{1-c}"


def board(bits, program, *, target="", east="", right="0", backend="auto"):
    if len(binary(bits)) == 4:
        u, v, b, c = map(int, bits)
        source = word(1974+2048*u+4096*v+64*b+c, 13)
        y = _evolve(1, 1)
        width, ticks = 1, 1
    else:
        source = station(bits)
        y = width = ticks = 0
    for op in program:
        y = _evolve((y << 30) | command(op), 17)
        width += 30
        ticks += 17
    tape = binary(target)
    if width:
        tape = preload(tape+word(y, width), ticks, (0,), backend)
    return Row(tape+source+binary(east), -len(tape), right=right)


@dataclass(frozen=True)
class Trace:
    backend: str
    stations: tuple[str, ...]


def replay(bits, program, *, replace=None, target="", east="", right="0", backend="auto"):
    """Run ordinary Rule 30, optionally replacing a triple before any instruction."""
    program = tuple(program)
    row = board(bits, program, target=target, east=east, right=right, backend=backend)
    replace = {} if replace is None else replace
    if any(i not in range(len(program)) or len(v) != 3 or set(v)-set("01-")
           for i, v in replace.items()):
        raise ValueError("assign three characters from 0, 1 and -")
    windows, expected, flips = [], [], []
    states = [produced(bits)]
    t, j = int(len(bits) == 4), 0
    for i, op in enumerate(program):
        windows.append((t, j-30, 42))
        expected.append(word(command(op), 30)+station(states[-1]))
        choice = replace.get(i, "---")
        actual = "".join(x if z == "-" else z for x, z in zip(states[-1], choice))
        flips.extend((t, j+k) for x, z, k in zip(states[-1], actual, (11, 7, 1)) if x != z)
        a, b, c = map(int, actual)
        h = {"SHIFT": b, "NOT": 1-b, "AND": b & c, "NAND": 1-(b & c),
             "RULE": rule110(a, b, c)}[op[:-1]]
        states.append(f"{h}{c}{op[-1]}")
        t += 17
        j -= 13
    windows.append((t, j-len(target), len(target)+12))
    expected.append(target+station(states[-1]))
    name, cells = sample(row, windows, backend=backend, flips=flips)
    for win, got, want in zip(windows, cells, expected, strict=True):
        if got != want:
            raise AssertionError((win, got, want))
    return Trace(name, tuple(states))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="0000")
    parser.add_argument("program", nargs="*", default=["RULE1", "RULE0", "NAND1"])
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--replace")
    args = parser.parse_args()
    replace = None if args.replace is None else {args.index: args.replace}
    print(replay(args.bits, args.program, replace=replace))


if __name__ == "__main__":
    main()
