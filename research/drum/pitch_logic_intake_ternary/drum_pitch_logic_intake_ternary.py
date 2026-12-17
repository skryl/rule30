"""Compute a chosen three-input function, then consume its value on the same Rule 30 orbit."""

from argparse import ArgumentParser
from ast import literal_eval
from functools import lru_cache
import re

from research.general.branches.branch import INVERSE_EXE
from research.compass.four_signed.compass_four_signed import inverse
from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_logic.drum_pitch_logic import ENTRY, NAND, check, script
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import CHOOSE, PAIR, ROOT, STOCK
from research.drum.pitch_logic_intake_triple.drum_pitch_logic_intake_triple import EDGE
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row


def _read():
    start = (ROOT / "DrumPitchLogicIntakeTernaryStart.lean").read_text()
    text = (ROOT / "DrumPitchLogicIntakeTernaryTable.lean").read_text()
    common = tuple(map(int, start.split("def common : List Nat := [")[1].split("]")[0].split(",")))
    words = tuple(int(x, 16) for x in re.findall(r"=> (0x[0-9a-f]+)", start))
    lists = text.split("def endings : List (List Nat) :=")[1].split("def ending ")[0]
    endings = tuple(map(tuple, literal_eval(lists.strip())))
    partitions = int(text.split("def partitions :=")[1].splitlines()[0], 16)
    choices = int(text.split("def choices :=")[1].splitlines()[0], 16)
    if len(common) != 657 or len(words) != 8 or len(endings) != 23 or {len(q) for q in endings} != {45}:
        raise ValueError("unexpected ternary decoder dimensions")
    return common, words, endings, partitions, choices


COMMON, WORDS, ENDINGS, PARTITIONS, CHOICES = _read()
START = PAIR + CHOOSE.commands() + COMMON
STOP = (len(START)+45)//3
WIDTH = 20+21*STOP
MUX = 0xCA  # c if a else d, indexed by 4*a+2*c+d


def compile_gate(table, emit=(1, 3)):
    """Choose one of 23 suffixes and the update from its four labels to emit[0] or emit[1]."""
    if not isinstance(table, int) or table not in range(256):
        raise ValueError("expected an eight-bit truth table")
    if len(emit) != 2 or any(not isinstance(v, int) or v not in range(4) for v in emit):
        raise ValueError("expected two register states")
    code = (CHOICES >> (9*table)) & 511
    i = code >> 4
    if i >= len(ENDINGS):
        raise ValueError("unknown decoder branch")
    return i, tuple(emit[(code >> k) & 1] for k in range(4))


def label(i, u):
    return (PARTITIONS >> (16*i+2*u)) & 3


@lru_cache(maxsize=8)
def _west(seq, backend):
    """A single inverse scan is faster than inverting 13 ticks separately per command."""
    if backend == "python" or not INVERSE_EXE.is_file():
        return strip(seq)
    z = 0
    for q in seq:
        z = _evolve((z << 19) | q, 13)
    return inverse(13*len(seq), f"{z:0{19*len(seq)}b}"[::-1], backend)


def install(size, program, table, u, backend="auto", right="0", *, emit=(1, 3)):
    """Only +15, +54 and +92 depend on the three-bit assignment u."""
    if not isinstance(u, int) or u not in range(8):
        raise ValueError("expected three bits")
    i, update = compile_gate(table, emit)
    seq = START + ENDINGS[i] + script(size, (update,) + tuple(program))
    west = _west(seq, backend)
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    packet = STOCK ^ (a << 22) ^ (c << 61) ^ ((1-d) << 99)
    return Row(west + f"{packet:0{WIDTH}b}"[::-1], -7-len(west), "0", right)


def replay(size, program, table, u, backend="auto", right="0", *, emit=(1, 3)):
    """Read the branch label, gate value and each subsequent register state."""
    program = tuple(tuple(f) for f in program)
    row = install(size, program, table, u, backend, right, emit=emit)
    i, update = compile_gate(table, emit)
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    before = [((0, 15, 1), str(a)), ((0, 54, 1), str(c)), ((0, 92, 1), str(d)),
              ((13, 9, 1), str(a)), ((485, -214, 1), "0"), ((4697, -2158, 1), str(a)),
              ((6786, EDGE[2*a+c]-3139, 1), str((a | (1-c)) ^ d)),
              ((15327, -7081, 335), f"{WORDS[u]:0335b}"[::-1])]
    for j, q in enumerate(START + ENDINGS[i]):
        before.append(((13*j, -26-6*j, 19), f"{q:019b}"[::-1]))
    for k, state in ((12, 2*a), (66, a), (120, 2*c+a), (174, a ^ c)):
        before.append(((39*k, -7-18*k, 20), f"{ENTRY[state]:020b}"[::-1]))
    for k in range(STOP):
        before.append(((17+39*k, -1-18*k, 1), str({12: a, 120: c}.get(k, 0))))
        if k % 6 in (2, 3):
            lit = (a and k == 12+2+36) or (c and k == 120+2+(18 if a else 36))
            before.append(((25+39*k, -1-18*k, 1), str(int(lit))))
    name, trace = check(row, size, (update,)+program, label(i, u), backend,
                        start=(17+39*STOP, -18*STOP), upstream=before)
    if trace[1] != emit[(table >> u) & 1]:
        raise AssertionError(("gate", u, trace[1], table))
    return name, trace


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=lambda x: int(x, 0), default=MUX, help="default 0xca is c if a else d")
    parser.add_argument("--all", action="store_true", help="all 256 truth tables on all eight inputs")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    runs = 0
    for table in range(256) if args.all else (args.table,):
        for u in range(8):
            name, (code, value, out) = replay(2, (NAND,), table, u, args.backend)
            if not args.all:
                print(name, f"{u:03b}", "label", f"{code:02b}", "gate", f"{value:02b}", "NAND", f"{out:02b}")
            runs += 1
    print(name, runs, "runs passed")
