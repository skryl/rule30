#!/usr/bin/env python3
"""Two gates at one stationary site, with a new bit between the gates."""
import argparse
from functools import cache
from typing import NamedTuple

from research.compass.write import compass_write as machine
from research.general.rule30.rule30 import Row
from research.general.orbits import orbits

# Low bit at address (0,0) in both tables. A and B are encoded
# independently. C is chosen without knowing the intermediate result.
# Unary encoding 2 is identity, 1 is complement, 0 and 3 are constants.
UNARY = (2, 1, 0, 3)
BASIS = (
    (1886975, 7, 7),   # NAND then NAND
    (29970, 7, 13),
    (308532, 7, 9),
    (124535, 14, 10),
    (7533, 6, 11),     # XOR then implication
    (14823, 6, 13),
    (326553, 6, 9),
    (2178610, 6, 10),
)


def gate(k, a, b):
    return k >> (2*a+b) & 1


def unary(m, a):
    return m >> a & 1


class Layout(NamedTuple):
    slot: int
    left: int
    right: int
    invert: bool
    fresh: int
    output: bool

    @property
    def word(self):
        return BASIS[self.slot][0]

    def program(self, a, b, c, flip=False):
        x = unary(self.left, a)
        y = unary(self.right, b)
        z = unary(self.fresh, c)
        return f"{x}{y}{'SI'[self.invert ^ flip]}{z}{'SI'[self.output]}"


@cache
def convert(raw, desired, second):
    for invert in (False, True):
        for left in ((2,) if second else UNARY):
            for right in UNARY:
                if all((gate(raw, unary(left, a), unary(right, b)) ^ invert) == gate(desired, a, b)
                       for a in range(2) for b in range(2)):
                    return left, right, invert
    return None


def layout(g, f):
    for slot, (_, first, second) in enumerate(BASIS):
        ab = convert(first, g, False)
        vc = convert(second, f, True)
        if ab and vc:
            return Layout(slot, *ab, *vc[1:])
    raise ValueError(f"no layout for {g:X}, {f:X}")


@cache
def seed(w, program):
    width, data = machine.seed(w, program)
    tail = "".join(str(machine.stock(-1-width-j)) for j in range(101))
    return Row(f"{data:0{width+203}b}"[::-1], -width, tail)


def replay(g, f, a, b, c, invert=False, flip=False, backend="auto"):
    """Read five successive results from the exact crop of one fixed-tail seed."""
    m = layout(g, f)
    program = m.program(a, b, c, invert)
    row = seed(m.word, program)
    windows = [(953 + 2634*i, 296, 1) for i in range(5)]
    name, samples = orbits.sample(row, windows, backend, flip=(6221, 296) if flip else None)
    first = gate(g, a, b) ^ invert
    second = gate(f, first ^ flip, c)
    expected = [program[0], program[1], str(first), program[3], str(second)]
    if list(samples) != expected:
        raise ValueError(f"observed {samples}, expected {expected}")
    return name, program, "".join(samples)


def encode(m):
    """Compact recipe, with the basis index in the low three bits."""
    return (m.slot + 8*m.left + 32*m.right + 128*m.invert +
            256*m.fresh + 1024*m.output)


def recipes():
    """Emit the small decision table checked separately by Lean."""
    rows = [[encode(layout(g, f)) for f in range(16)] for g in range(16)]
    return "["+",\n   ".join("["+",".join(map(str, row))+"]" for row in rows)+"]"


def verify():
    """Check all 256 pairs on all eight inputs and both forms of intervention."""
    from itertools import product
    tested = 0
    for g, f in product(range(16), repeat=2):
        for a, b, c in product(range(2), repeat=3):
            params = g, f, a, b, c
            _, _, base = replay(*params)
            _, _, changed = replay(*params, flip=True)
            _, _, inverse = replay(*params, invert=True)
            if changed[:3] != base[:3] or inverse[3:] != changed[3:] or inverse[2] == changed[2]:
                raise ValueError(f"comparison failed at {params}")
            tested += 1
        if f == 15:
            print(f"{tested}/2048 input combinations checked", flush=True)
    print(f"{3*tested} physical trajectories agree.")


def javascript():
    """Export the encodings and the two fixed detector patterns for the lab."""
    import json
    from research.compass.write import compass_label
    masks = []
    for tag in ("I", "SI"):
        d = compass_label.label(tag)
        bits = f"{d.word:0{d.width}b}"[::-1]
        chunks = [json.dumps(bits[i:i+104]) for i in range(0, len(bits), 104)]
        masks.append(f'  {tag}: ' + '+\n    '.join(chunks))
    return ("// Encodings and fixed detector words. Regenerate with\n"
            "// python3 -m research scanner_chain --javascript > docs/stationary-layout.mjs\n"
            f"export const basis={json.dumps(BASIS)};\n"
            f"export const grid={recipes()};\n"
            "export const marks={\n"+",\n".join(masks)+"\n};")



def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("gates", nargs="?", default="77", help="two hexadecimal tables, bit 2*A+B")
    p.add_argument("bits", nargs="?", default="111", help="three bits A, B, C")
    p.add_argument("--invert", action="store_true", help="invert the first computation by program")
    p.add_argument("--flip", action="store_true", help="flip site 296 after tick 6221 on a comparison copy")
    p.add_argument("--recipes", action="store_true", help="print all 256 recoding choices")
    p.add_argument("--verify", action="store_true", help="replay every pair and comparison")
    p.add_argument("--javascript", action="store_true", help="emit the simulator layout data")
    args = p.parse_args()
    if args.verify:
        verify()
        return
    if args.javascript:
        print(javascript())
        return
    if args.recipes:
        print(recipes())
        return
    if len(args.bits) != 3 or set(args.bits) - set("01"):
        p.error("enter three input bits")
    if len(args.gates) != 2 or set(args.gates.upper()) - set("0123456789ABCDEF"):
        p.error("enter two hexadecimal digits")
    g, f = (int(x, 16) for x in args.gates)
    name, program, out = replay(g, f, *map(int, args.bits), args.invert, args.flip)
    print(f"Word {layout(g, f).word}, program {program} on {name}.")
    for i, x in enumerate(out):
        change = f" then flip to {1-int(x)}" if i == 2 and args.flip else ""
        print(f"{953+2634*i:5}  {program[i]}  {x}{change}")


if __name__ == "__main__":
    main()
