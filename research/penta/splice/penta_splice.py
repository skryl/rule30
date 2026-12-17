"""A generated wire completes a new 19-bit operation in the same Rule 30 orbit."""
from argparse import ArgumentParser

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row

CLOCK = 140453
KEY = (12505, 12537)
PACKET = (50, 178)


def bits(word, n):
    return f"{word:0{n}b}"[::-1]


def west(program, backend="auto"):
    """Supply the next stage from right to left in time, independent of data."""
    def put(tape, q, width=19):
        return inverse(13, tape+bits(_evolve(q, 13), width), backend)
    tape = ""
    for p, b in reversed(program):
        for _ in range(3):
            tape = put(tape, CLOCK)
        # Make room for two fixed low packet bits. The third is the command.
        tape = put(tape, KEY[p]+(2 << 16), 18)[:-2]
        tape = put(tape, CLOCK+(b << 18))
    return tape


def seed(program, d, backend="auto", east=""):
    pre = west(program, backend)
    assert len(pre) == 92*len(program)
    return Row(pre+bits(PACKET[d], 8)+east, -len(pre))


def windows(n):
    for i in range(n):
        yield 65*i, -27*i-1, 9
        yield 65*i+13, -27*i-22, 19
    yield 65*n, -27*n, 8


def replay(program, d, backend="auto", *, edit=None, east=""):
    n = len(program)
    if edit is not None and not 0 <= edit < n:
        raise ValueError("edit outside program")
    flip = None if edit is None else (65*edit+13, -27*edit-4)
    name, words = sample(seed(program, d, backend, east), windows(n), backend, flip=flip)
    states, instructions = [int(d)], []
    for i, (p, b) in enumerate(program):
        begin, generated = words[2*i:2*i+2]
        assert begin == str(int(b))+bits(PACKET[d], 8)
        bit = int(d or b)
        assert generated == bits(KEY[p]+(2 << 16)+(bit << 18), 19)
        instructions.append(int(generated[::-1], 2))
        d = bit ^ (i == edit) ^ (not p)
        states.append(d)
    assert words[-1] == bits(PACKET[d], 8)
    return name, states, instructions


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="*",
                        metavar="PB", help="mode and operand, 00 01 10 or 11")
    parser.add_argument("--data", type=int, choices=[0, 1], default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--edit", type=int, help="toggle the generated bit at this zero-based step")
    args = parser.parse_args()
    if any(pair not in ("00", "01", "10", "11") for pair in args.program):
        parser.error("each operation takes two bits")
    program = [tuple(map(int, pair)) for pair in args.program or ["00", "10", "11", "00"]]
    backend, states, instructions = replay(program, args.data, args.backend, edit=args.edit)
    print(f"{backend}, {len(program)} blocks, {65*len(program)} ticks")
    print("  step   tick    site    wire   opcode    computation")
    for i, ((p, b), q) in enumerate(zip(program, instructions)):
        print(f"{i:6} {65*i+13:6} {-27*i-4:7} {q >> 18:7} {q:8}    "
              f"{states[i]} {'OR' if p else 'NOR'} {b}"
              f"{' (flipped)' if i==args.edit else ''} -> {states[i+1]}")


if __name__ == "__main__":
    main()
