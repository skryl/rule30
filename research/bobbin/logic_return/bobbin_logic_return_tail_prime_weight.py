"""A five-state processor with an independent signed-update counter."""

from argparse import ArgumentParser
from functools import cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_switch as switch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PART = {**switch.TILES, "a": switch.TILES["0"], "b": switch.TILES["1"],
        "0": finger.DIRECT[0], "1": finger.DIRECT[1]}
PLUS = ("ZXZbaZ1XXXb", "XZbaZ1XXXbZ", "baZ1XXXbZXZ", "aZ1XXXbZXZb", "XXbZXZbaZ1X")
MINUS = ("XXbbZXXb01", "XbbZXXb01X", "XXb01XXbbZ", "Xb01XXbbZX", "b01XXbbZXX")
TABLE = {"?": ("ZaaZaa", 518, 8912), "0": (None, 565, 9586), "1": (None, 565, 9586)}
TABLE.update({f"+{k}": (s, 762, 12940) for k, s in enumerate(PLUS)})
TABLE.update({f"-{k}": (s, 693, 11788) for k, s in enumerate(MINUS)})


@cache
def word(op):
    """Return the passive fields of one literal opcode."""
    if op not in TABLE:
        raise ValueError(f"unknown opcode {op!r}")
    code = TABLE[op][0]
    return finger.word(int(op)) if code is None else "".join(PART[c] for c in code)


@cache
def block(op):
    return "".join(finger.PHASE[int(c)] for c in word(op))


def install(program):
    """Concatenate fixed packets and copy each pin directly."""
    tape = finger.START + "".join(map(block, program))
    return Row(tape[::-1], 1-len(tape))


def locations(program):
    """Read times and sites depend only on the instruction schedule."""
    tick, ray = 10, 36
    for op in program:
        if op == "?":
            yield tick+192, tick+192-ray-265
        _, k, w = TABLE[op]
        tick += 12*k
        ray += w


def replay(program, backend="auto"):
    """Simulate the ordinary orbit at all selected spacetime positions."""
    program = tuple(program)
    row = install(program)
    windows = [(t, x, 1) for t, x in locations(program)]
    return sample(row, windows, backend)


def execute(program):
    """Reference execution, including underflow validation."""
    state, count, output = 2, 0, []
    for op in program:
        if op not in TABLE:
            raise ValueError(f"unknown opcode {op!r}")
        if op == "?":
            output.append(str(int(count > 0)))
        elif op in ("0", "1"):
            state = finger.UPDATE[int(op)][state]
        elif int(op[1]) == state:
            count += 1 if op[0] == "+" else -1
            if count < 0:
                raise ValueError("negative count")
    return state, count, output


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="space-separated opcodes, e.g. '? +2 ? 0 -4 ?'")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    program = args.program.split()
    state, count, expected = execute(program)
    used, cells = replay(program, args.backend)
    if list(cells) != expected:
        raise RuntimeError((cells, expected))
    print(used, "probes", "".join(cells), "reference state", state, "count", count)


if __name__ == "__main__":
    main()
