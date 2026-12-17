#!/usr/bin/env python3
"""Find input words for finite scanner traces. Verify on an independent full cone."""
from research import REPO_ROOT
import argparse
import json
from functools import lru_cache
from pathlib import Path
import subprocess

from research.compass.scanner.compass_scanner import PERIOD, MARKER, control, start, window
from research.general.orbits import orbits
from research.general.rule30.rule30 import Row

EXE = REPO_ROOT.joinpath("scanner_search")
TABLE = REPO_ROOT.joinpath("docs") / "scanner-inputs.mjs"
WIDTH = 12


@lru_cache(maxsize=6)
def left(n):
    return "".join(map(str, reversed(window(n+1))))


def seed(w, n):
    prefix = left(n)
    return Row(prefix+f"{start(w):0203b}"[::-1], -len(prefix))


def samples(n):
    return [(i*PERIOD+t, pos, width)
            for i in range(n)
            for t, pos, width in ((950, 297, 3), (953, 296, 1), (1791, 150, 1), (1796, 149, 1))]


def observe(w, n, backend="auto"):
    """Direct simulation. Never replace the state or insert new controller cells."""
    name, values = orbits.sample(seed(w, n), samples(n), backend)
    output = []
    for i in range(n):
        triple, bit, zero, reset = values[4*i:4*i+4]
        a, b, c = map(int, triple)
        if int(bit) != 1-(a & (b | c)) or int(zero) == int(bit) or reset != "1":
            raise ValueError(f"bad pass {i} for input {w}")
        output.append(bit)
    return name, "".join(output)


def read_table():
    data = TABLE.read_text().split("export const scannerInputs=")[1]
    return json.loads(data.removesuffix(";\n"))


def render(words):
    rows = ["  "+",".join(map(str, words[j:j+16])) for j in range(0, len(words), 16)]
    prefix = left(WIDTH)[::-1]
    hexdigits = f"{int(prefix,2):x}"
    chunks = [json.dumps(hexdigits[i:i+96]) for i in range(0, len(hexdigits), 96)]
    return ("// Common left tape, nearest bit first. Includes one extra pass for the detector.\n"
            'export const scannerWindow=BigInt("0x"+\n  '+"+\n  ".join(chunks)+
            f').toString(2).padStart({len(prefix)},"0");\n\n'
            "// Initial words indexed by the first twelve measured bits, earliest bit first.\n"
            "// Regenerate with python3 -m research scanner_search --write.\n"
            "export const scannerInputs=[\n"+",\n".join(rows)+"\n];\n")


def verify(words, n=WIDTH, backend="auto"):
    if len(words) != 1 << n or len(set(words)) != 1 << n:
        raise ValueError("incomplete table or duplicate inputs")
    for target, w in enumerate(words):
        name, seen = observe(w, n, backend)
        if seen != f"{target:0{n}b}":
            raise ValueError(f"input {w} gave {seen} for index {target}")
        if (target+1) % 512 == 0:
            print(f"{target+1}/{len(words)} traces checked on {name}", flush=True)
    print(f"Verified {len(words)} traces and {len(words)*n} physical outputs. Largest input {max(words)}.")


def run_backend(backend, *args):
    if not EXE.is_file():
        raise FileNotFoundError("build scanner_search with make scanner_search")
    fixed = f"{control():0{PERIOD}b}"[::-1]+" "+f"{MARKER:0202b}"[::-1]+"\n"
    task = subprocess.run([EXE, backend, *map(str, args)], input=fixed,
                          check=True, capture_output=True, text=True)
    return task.stdout.splitlines()


def chain(g, f, start, stop, backend="auto"):
    """Find the first witness in [start, stop) for two successive gates.

    Gate bit 2*a+b is the output at inputs a,b. The second gate
    must also work when the first answer is inverted in isolation.
    """
    if not (0 <= g < 16 and 0 <= f < 16 and 0 <= start < stop < 1 << 64):
        raise ValueError("use two four-bit gates and a nonempty unsigned interval")
    line, = run_backend(backend, g, f, start, stop)
    name, value = line.split()
    if value == "none":
        return name, None
    w = int(value)
    if not start <= w < stop:
        raise ValueError("out-of-range witness")
    return name, w


def search(n, count, backend="auto"):
    """Skip only branches with a complete set of earlier witnesses."""
    header, *matches = run_backend(backend, n, count)
    name, tested = header.split()
    words = [None]*(1 << n)
    for line in matches:
        key, value = map(int, line.split())
        if not 0 <= key < len(words) or not 0 <= value < int(tested) or words[key] is not None:
            raise ValueError("invalid witness list")
        words[key] = value
    return name, int(tested), words


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=WIDTH)
    parser.add_argument("--count", type=int, default=1 << 18, help="exclusive input limit")
    parser.add_argument("--backend", default="auto", choices=["auto", "scalar", "avx2", "avx512"])
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--chain", metavar=("G", "F", "START", "STOP"), type=int, nargs=4,
                       help="search [START, STOP) for two chained gates numbered 0–15")
    group.add_argument("--verify", action="store_true", help="check the published table on full cones")
    group.add_argument("--write", action="store_true", help="regenerate, verify and save the table")
    group.add_argument("--show", metavar="BITS", help="look up an output prefix in the published table")
    args = parser.parse_args()
    if args.chain is not None:
        try:
            name, w = chain(*args.chain, args.backend)
        except ValueError as err:
            parser.error(str(err))
        print(f"{name} found input {w}" if w is not None else f"{name} found no input in range")
        return
    if (args.verify or args.write or args.show is not None) and args.width != WIDTH:
        parser.error(f"published table has width {WIDTH}")
    if args.show is not None:
        bits = args.show
        if not bits or len(bits) > WIDTH or set(bits) - set("01"):
            parser.error("supply 1–12 output bits, earliest first")
        words = read_table()
        size = 1 << (WIDTH-len(bits))
        start_index = size*int(bits, 2)
        value = min(words[start_index:start_index+size])
        backend, out = observe(value, len(bits), args.backend)
        if out != bits:
            raise ValueError("trace does not match the requested prefix")
        print(f"Input {value} gives {out} on {backend}.")
        return
    if args.verify:
        verify(read_table(), WIDTH, args.backend)
        return
    if not 1 <= args.width <= 22 or not 1 <= args.count < 1 << 64:
        parser.error("use width 1–22 and a positive input limit below 2^64")
    name, tested, words = search(args.width, args.count, args.backend)
    missing = words.count(None)
    print(f"{name} checked {tested} inputs. Found {len(words)-missing}/{len(words)} prefixes.")
    if args.write:
        if missing:
            parser.error("incomplete search, the existing table is unchanged")
        verify(words, WIDTH, args.backend)
        TABLE.write_text(render(words))
    elif args.width == WIDTH and not missing:
        print("Matches stored table" if words == read_table() else "Differs from stored table")


if __name__ == "__main__":
    main()
