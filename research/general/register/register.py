"""Search for two-bit register instructions and replay them in Rule 30."""
import argparse
from collections import deque
import json

from research.general.carrier.carrier import BACKGROUND
from research.general.rule30.rule30 import Row, binary


# The code 10a1aa0b starts at site 1. All physical words are low-bit first.
WORDS = (9, 61, 137, 189)
INSTRUCTIONS = (
    "120122", "000122", "0120122", "22",
    "22000122", "0101122", "2", "0332222",
    "2000122", "222", "0131222", "20332222",
    "2222", "012222", "0003322", "12222",
)
LOAD = ("00222", "00012")


def transition(r, pulse):
    z = (r << 2) | pulse
    return (z ^ (z >> 1 | z >> 2)) & 255


def discover():
    """Each search state jointly represents all four initially independent inputs."""
    todo = deque([(WORDS, "")])
    visited = {WORDS}
    instructions = {}
    actions = set()
    while todo:
        row, path = todo.popleft()
        for pulse in range(4):
            dst = tuple(transition(r, pulse) for r in row)
            digits = path+str(pulse)
            if all(r in WORDS for r in dst):
                # Target bit i gives the new high register on input i.
                truth = sum((r >> 7) << i for i, r in enumerate(dst))
                actions.add(dst)
                rank = (any(r & 4 for r in dst), len(digits), digits)
                if truth not in instructions or rank < instructions[truth]:
                    instructions[truth] = rank
            if dst not in visited:
                visited.add(dst)
                todo.append((dst, digits))
    return dict(states=len(visited), actions=len(actions),
                instructions=[instructions[g][2] for g in range(16)])


def drive(program, data):
    """Reconstruct a finite left patch from command pairs and the carrier.

    Only program digits are used for the inverse calculation. The payload
    on sites 1 and above is copied independently after compilation.
    """
    if set(program) - set("0123"):
        raise ValueError("expected pulse digits from 0 to 3")
    width = 28*len(program)
    carrier = list(map(int, BACKGROUND))
    for _ in range(len(program) % 4):
        carrier = [carrier[i-2] ^ (carrier[i-1] | carrier[i]) for i in range(28)]
    ys = [carrier[-(j % 28)] for j in range(width)]
    for digit in reversed(program):
        u, v = int(digit) & 1, int(digit) >> 1
        for i, y in enumerate(ys):
            ys[i] = v
            u, v = y ^ (u | v), u
    left = BACKGROUND[0]+BACKGROUND[:0:-1]
    return Row("".join(map(str, reversed(ys)))+binary(data), 1-width, left)


def fields(ab):
    if len(binary(ab)) != 2:
        raise ValueError("two bits required")
    a, b = ab
    return f"10{a}1{a}{a}0{b}"


def compile_gates(gates, ab):
    return drive("".join(INSTRUCTIONS[int(g, 16)] for g in gates), fields(ab))


def compile_nand(bits):
    if len(binary(bits)) < 2:
        raise ValueError("need at least two operands")
    nand = INSTRUCTIONS[7]
    pulses = nand+"".join(LOAD[int(c)]+nand for c in bits[2:])+"0"
    return drive(pulses, fields(bits[:2]))


def compile_fold(gate, bits):
    """A single running bit. Use the Boolean map selected by each input."""
    if not binary(bits) or not 0 <= gate < 16:
        raise ValueError("need a gate in 0..15 and a nonempty input")
    program = ""
    for c in bits[1:]:
        outputs = (gate >> (2*int(c))) & 3
        program += "3102"[outputs]  # 00 set low, 01 invert, 10 hold, 11 set high
    return drive(program, bits[0])


def sample(row, end, n=8):
    """Read sites 1-t through n-t by a packed Rule 30 cone."""
    x = sum(row[j] << (j-1+2*end) for j in range(1-2*end, n+1))
    for t in range(end+1):
        yield (x >> (2*(end-t))) & ((1 << n)-1)
        x ^= (x >> 1) | (x >> 2)


def run_nand(bits):
    row = compile_nand(bits)
    end = 8+12*(len(bits)-2)
    for t, r in enumerate(sample(row, end+16)):
        if 7 <= t < end and (t-7) % 12 == 0 or t >= end and (t-end) % 4 == 0:
            yield t, 8-t, r >> 7


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    task = parser.add_mutually_exclusive_group(required=True)
    task.add_argument("--search", action="store_true")
    task.add_argument("--nand", help="fold NAND over two or more bits")
    task.add_argument("--gates", nargs=2, metavar=("HEX", "AB"),
                      help="sequence of hexadecimal truth tables and initial two bits")
    args = parser.parse_args()
    if args.search:
        print(json.dumps(discover(), separators=(",", ":")))
    elif args.nand is not None:
        for t, site, value in run_nand(args.nand):
            print(f"tick {t:4}  site {site:4}  bit {value}")
    else:
        gates, ab = args.gates
        checkpoints = {0}
        for g in gates:
            checkpoints.add(max(checkpoints)+len(INSTRUCTIONS[int(g, 16)]))
        for t, r in enumerate(sample(compile_gates(gates, ab), max(checkpoints))):
            if t in checkpoints:
                print(f"tick {t:4}  sites {1-t:4}..{8-t:4}  register {(r >> 2) & 1}{r >> 7}")
