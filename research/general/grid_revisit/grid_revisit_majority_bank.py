"""A signed program selects a 24-tick clock on a finite western memory.

All raw bank cells are constructed before the instruction operands are
placed. The second replay changes the first emitted comparison only.
Each string in the memory trace goes west in increasing ray order.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_majority_signed_zero as zero
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import unscan
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


WAVE = ("212122021202021201212121", "220202121212012121202021")


def path(m, mode, operand):
    """Incoming trace at ray n+4. Independent of all signed input bits."""
    if m < 0 or mode not in (0, 1) or operand not in (0, 1):
        raise ValueError("expecting a length, mode and binary operand")
    x = mode + 2*(1-mode) + 4*mode + 8*operand
    result = []
    for c in (Q*(3+14*m)+Q[:6])[8:]:
        result.append("0122"[x >> 2])
        x ^= ((x << 1) | (x << 2) | ((1 << int(c))-1)) & 15
    return "".join(result)


def board(program, bits, mode, memory):
    """Install an arbitrary finite register starting at the generated comparison."""
    if not binary(memory):
        raise ValueError("expected at least one memory bit")
    m = len(program)
    operand = 1 ^ int(memory[0]) ^ (mode & (m % 2))
    prefix = unscan(path(m, mode, operand), memory[1:])
    row = zero.mode_layout(program, bits, mode, operand)
    return Row(prefix[::-1]+row.data, row.start-len(prefix))


@dataclass(frozen=True)
class Bank:
    engine: str
    count: int
    control: int
    issued: tuple[str, ...]
    changed: tuple[str, ...]


def replay(program, bits, mode, memory, *, backend="auto"):
    """Probe every possible two-slot boundary before locating the last one."""
    row = board(program, bits, mode, memory)
    m = len(program)
    t, w = zero.signed.date(m)+1, len(memory)
    flag = (t, 1, 1)
    cells = [(t+24*j, 24*j-1-w, w) for j in range(m//2+1)]
    marks = [zero.probes(t-1, -1, j, 0)[:2] for j in range(m+1)]
    reads = sorted(set([flag]+cells+[p for pair in marks for p in pair]))
    engine, v = sample(row, reads, backend)
    seen = dict(zip(reads, v, strict=True))
    i = next((j for j, (f, _) in enumerate(marks) if int(seen[f]) == mode), None)
    if i is None:
        raise ValueError("no terminal slot")
    count = 2*i+(mode ^ int(seen[marks[i][1]][1]))
    _, a = sample(row, reads, backend, flip=(t, 1))
    edited = dict(zip(reads, a, strict=True))
    active = cells[:i//2+1]
    return Bank(engine, count, int(seen[flag]),
                tuple(seen[p][::-1] for p in active),
                tuple(edited[p][::-1] for p in active))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("program")
    ap.add_argument("bits")
    ap.add_argument("mode", type=int, choices=[0, 1])
    ap.add_argument("memory")
    ap.add_argument("--backend", default="auto")
    opt = ap.parse_args()
    bank = replay(opt.program, opt.bits, opt.mode, opt.memory, backend=opt.backend)
    print(bank.engine, "count", bank.count, "control", bank.control)
    for j, (x, y) in enumerate(zip(bank.issued, bank.changed)):
        print("slot", 2*j, "memory", x, "after flip", y)


if __name__ == "__main__":
    main()
