"""Physical execution of the three-state scan and a test of input coupling.

Only fixed inverse trit histories and literal instruction choices are used
for packing. The trajectory is measured on a single, unedited orbit.
"""
from argparse import ArgumentParser
from itertools import product
from subprocess import run

from research import REPO_ROOT
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_trigger as branch
from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow as flow
from research.general.complexity.sweep import DEMO, code, trace
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

TICKS = 8*flow.TICKS + branch.TRIGGER_TICKS
WIDTH = 8*flow.WIDTH + branch.TRIGGER_WIDTH
PRELOAD = REPO_ROOT / "preload_fast"


class Segments:
    """Same interface as the ray compiler. Apply the inverse one block at a time."""
    def __init__(self):
        self.parts = []

    def append(self, value, length, past):
        # Binary words run left to right in increasing spatial site order.
        self.parts.append((f"{value:0{length}b}", past))

    def build(self, backend="auto"):
        text = ""
        for raw, past in reversed(self.parts):
            if past and text:
                # Trit 2 has the near cell high, trit 1 only the far cell.
                drive = past[::-1].translate(str.maketrans("012", "021"))
                proc = run([PRELOAD, backend], input=f"{len(drive)} {drive} {text}\n",
                           check=True, capture_output=True, text=True)
                _, text = proc.stdout.splitlines()
            text += raw
        return text


def layout(layers, bits):
    if any(len(layer) != 3 for layer in layers):
        raise ValueError("this physical trigger supports three states")
    if any(b not in (0, 1) for b in bits):
        raise ValueError("expected a binary assignment")
    builder = Segments()
    builder.append(branch.HEAD[0], 16, "")
    for layer in layers:
        for i, vertex in enumerate(layer):
            if not 0 <= vertex.key < len(bits):
                raise ValueError("missing input")
            branch.append_trigger(builder)
            block = code(3, i, vertex)
            raw = "".join(flow.instruction(c.charge, c.next_bit,
                         0 if c.key is None else bits[c.key]) for c in block)
            builder.append(int(raw[::-1], 2), len(raw), branch.HISTORY*(303*len(block)))
    builder.append(int(flow.TILES[0][:11][::-1], 2), 11, "")
    return builder


def seed(layers, bits, backend="auto"):
    raw = layout(layers, bits).build(backend)
    width = len(raw)
    if width != 27 + 3*len(layers)*WIDTH:
        raise AssertionError("incorrect board size")
    # The proof starts the ordinary row two ticks into the moving frame.
    word = int(raw, 2)
    for _ in range(2):
        word ^= (word << 1) | (word << 2)
    return Row(f"{word % (1 << width):0{width}b}", 1-width)


def sample_program(row, depth, backend="auto"):
    if depth < 0 or len(row.data) != 27 + 3*depth*WIDTH:
        raise ValueError("invalid board or number of layers")
    windows = []
    for j in range(3*depth):
        # Read the count and live bit entering the arithmetic block.
        tick = j*TICKS + branch.TRIGGER_TICKS - 2
        ray = 16 + j*WIDTH + branch.TRIGGER_WIDTH
        windows.extend((tick+i, tick+i-ray+1, 2) for i in range(72))
    t = 3*depth*TICKS + 13
    windows.append((t, t-(26+3*depth*WIDTH), 1))
    engine, result = sample(row, windows, backend)
    controls = []
    for j in range(3*depth):
        word = "".join("2" if x == "1" else y for x, y in result[72*j:72*j+72])
        count = 0
        while word.startswith(branch.prime.Q):
            count += 1
            word = word[12:]
        match = [i for i, codeword in enumerate(branch.REGISTER) if word.startswith(codeword)]
        if len(match) != 1:
            raise ValueError(f"lost marker after trigger {j}")
        controls.append((count, match[0]))
    return engine, controls, int(result[-1])


def dependencies(words):
    """Which initial sites vary with at least one, two or three inputs?"""
    if len(words) != 8:
        raise ValueError("supply rows in binary assignment order 000 through 111")
    masks = []
    for change in (4, 2, 1):
        mask = 0
        for j, row in enumerate(words):
            mask |= row ^ words[j ^ change]
        masks.append(mask)
    a, b, c = masks
    return a | b | c, (a & b) | (a & c) | (b & c), a & b & c


def audit(backend="auto"):
    words = []
    for bits in product((0, 1), repeat=3):
        row = seed(DEMO, bits, backend)
        engine, markers, answer = sample_program(row, len(DEMO), backend)
        counts = [0, *trace(DEMO, bits)]
        if (markers != [(c, int(c == 0)) for c in counts[:-1]] or
                answer != int(counts[-1] == 0) or answer != sum(bits) % 2):
            raise RuntimeError(f"incorrect execution on {bits}")
        words.append(int(row.data, 2))
        print(engine, "".join(map(str, bits)), "answer", answer, "all nine markers verified")
    one, two, three = dependencies(words)
    print("Vary with at least one, two, three inputs", *(m.bit_count() for m in (one, two, three)))
    if two:
        ray = (two & -two).bit_length() - 1
        print("First mixed site", -ray, "initial bits", "".join(str(w >> ray & 1) for w in words))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", default="101", nargs="?")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--audit", action="store_true", help="replay all inputs and test pin independence")
    args = parser.parse_args()
    if args.audit:
        audit(args.backend)
        return
    if len(args.bits) != 3 or set(args.bits) - set("01"):
        parser.error("expected three bits")
    bits = tuple(map(int, args.bits))
    row = seed(DEMO, bits, args.backend)
    engine, controls, answer = sample_program(row, len(DEMO), args.backend)
    print(engine, len(row.data), "cells,", 9*TICKS+13, "ticks")
    for j, (count, bit) in enumerate(controls):
        print(f"layer {j//3} vertex {j%3} count {count} zero {bit}")
    print(f"site {-40518*len(DEMO)-13} answer {answer}")
    if answer != sum(bits) % 2:
        raise RuntimeError("incorrect parity")


if __name__ == "__main__":
    main()
