"""Experimental passive five-state timing on a period-29 background."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


CLOCK = "00001212020212121212121220122"
# Bit zero is the western cell, on the output side of a plate.
RAW = ((59, 0xe3d4ef7e573d80), (35, 0x6e5a9ca00))
START = 0xbf359c00ecdd54acee11d1950cf327184bdc5c887da2e512961134ead99ff24eed970b
PHASES = (26, 14, 2, 12, 28)
A = "0"
B = "100000101001011111001000000" + "0"*20
BLOCKS = ("0011011", "0011110", "0101101", "0110011", "0110110")
MAPS = ("14230", "14023", "32410", "13204", "12034")
WIDTH = 10309
TICKS = 8085
SHIFT = 151


@cache
def plates(digit):
    """All phases, accounting for the current eastern trit each tick."""
    width, value = RAW[digit]
    phases = []
    for trit in CLOCK:
        phases.append(f"{value:0{width}b}"[::-1])
        x = value | ((0, 2, 3)[int(trit)] << width)
        value = (x ^ ((x >> 1) | (x >> 2))) % (1 << width)
    assert value == RAW[digit][1]
    return tuple(phases)


def segment(letter, phase):
    """One independent slot. Neither the incoming state nor prior letters are read."""
    digits = "".join((A, B)[int(x)] for x in BLOCKS[letter])
    chunks = []
    for bit in digits:
        chunks.append(plates(int(bit))[phase % 29])
        phase += bit == "0"
    return "".join(reversed(chunks))


def board(script):
    if not script or set(script) - set("01234"):
        raise ValueError("use a nonempty string over 0 through 4")
    data = [f"{START:b}"[::-1]]
    for i, command in enumerate(script):
        data.append(segment(int(command), PHASES[0] + SHIFT*i))
    return Row("".join(reversed(data)), -WIDTH*len(script))


def predict(script):
    state = 0
    for c in script:
        state = int(MAPS[int(c)][state])
        yield state


def observe(script, backend="auto"):
    """A preselected raw bit per slot. No state information enters the orbit."""
    windows = []
    for i in range(1, len(script)+1):
        tick = TICKS*i + PHASES[2] - PHASES[0]
        windows.append((tick, tick - WIDTH*i + 1, 1))
    engine, answers = sample(board(script), windows, backend)
    return engine, "".join(answers)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("script", help="instructions 0 through 4")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, raw = observe(args.script, args.backend)
    expected = "".join("1" if s == 2 else "0" for s in predict(args.script))
    print("Experimental period-29 replay via", engine)
    print("state 2", expected)
    print("raw bit", raw)
    if expected != raw:
        raise SystemExit("candidate failed on this script")


if __name__ == "__main__":
    main()
