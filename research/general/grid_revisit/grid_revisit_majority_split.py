"""A computed bit writes two protected bits and controls the next XOR.

Each opcode k specifies four bits, from low to high. The first two are
the lower output for input zero and one. The next two give the other
output. The program and apertures are compiled before loading any pin.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_majority_store as store
from research.general.lamp_stop.borrow_script import Op, parse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

ANCHOR = (Op(2, 0),)*25
WRITES = (
    (Op(13, 1), Op(8, 0)), (Op(5, 1), Op(8, 1)),
    (Op(2, 0), Op(10, 1)), (Op(3, 1), Op(7, 1)),
    (Op(0, 0), Op(8, 1)), (Op(1, 0), Op(8, 1)),
    (Op(4, 1), Op(4, 1)), (Op(2, 1), Op(3, 0)),
    (Op(2, 0), Op(4, 0)), (Op(8, 1), Op(4, 1)),
    (Op(1, 0), Op(4, 1)), (Op(7, 0), Op(13, 1)),
    (Op(0, 1), Op(0, 0)), (Op(2, 0), Op(4, 1)),
    (Op(2, 0), Op(10, 0)), (Op(11, 1), Op(13, 1)),
)
LONG_WAIT = 28678


def layout(command, word, jobs=(), *, r=0, wait=0, program=None, weights=(1,), backend="auto"):
    """Use the phase choices of Fan.prepare, Fan.radius and Fan.waitAt."""
    if command not in range(16) or r < 0 or wait < 0:
        raise ValueError("expected a four-bit command and nonnegative delays")
    ticks = sum(j.ticks() for j in jobs)
    t = (1543+360*len(weights)+768*sum(weights) if program is None
         else store.counter.date(len(program)))
    prep = tuple(jobs)
    if (ticks+t) % 2 == 0:
        ticks += 7
        prep += (Op(2, 0),)
    base = t+3+2*len(binary(word))+ticks+190
    radius = 2*r+(base//2) % 2
    n = base+2*radius
    m = 3-(n//4) % 4+4*wait
    h = store.install("", word, prep+ANCHOR+WRITES[command], r=radius, wait=m,
                      program=program, weights=tuple(weights), backend=backend)
    if n != h.release or n % 4 or (h.date-n) % 16 != 14:
        raise AssertionError("incorrect release phase")
    return h


@dataclass(frozen=True)
class Report:
    engine: str
    pins: tuple[int, ...]
    release: int
    first: int
    generated: int
    workspace: int
    phase: int
    reads: str
    counter: tuple[str, ...]
    carry: str | None


def replay(bits, command, word="", jobs=(), *, r=0, wait=0, program=None, weights=(1,),
           steps=8, flip=None, upper=False, backend="auto"):
    """Sample the two stationary receptions and the recurring moving update.

    The optional upper check uses the same row and requests a very long
    slide. A diagnostic edit can toggle the actual incoming bit only.
    """
    if len(binary(bits)) != (len(weights) if program is None else len(program)):
        raise ValueError("one raw pin per command or weight required")
    if steps < 0 or flip not in (None, "generated"):
        raise ValueError("invalid number of steps or diagnostic")
    if upper:
        wait += LONG_WAIT
    h = layout(command, word, tuple(jobs), r=r, wait=wait, program=program,
               weights=tuple(weights), backend=backend)
    row = h.board.row(int(bits[::-1] or "0", 2))
    n, a = h.release, h.date
    b, c = h.slide+118, h.slide+214124
    generated = (n-190, a-(n-190), 1)
    edit = generated[:2] if flip else None
    workspace = (n-15, a-1-(n-15), 90)
    phase = (n+128, a-1-(n+128), 90)
    reads = [(a, 0, 1), (b, 0, 1), (b+4, -4, 1)]
    registers = [[(b+4*q, j-118-4*q, 1) for j in store.SITES[:2]] for q in range(steps+1)]
    last = [(c, j-214124, 1) for j in store.SITES]+[(c+4, -4, 1)] if upper else []
    windows = sorted(set([generated, workspace, phase]+reads+last+
                         [w for group in registers for w in group]))
    engine, raw = sample(row, windows, backend, flip=edit)
    seen = dict(zip(windows, raw, strict=True))
    def read(windows):
        return "".join(seen[w] for w in windows)
    return Report(engine, h.board.pins, n, a, int(seen[generated]),
                  int(seen[workspace][::-1], 2), int(seen[phase][::-1], 2),
                  read(reads), tuple(map(read, registers)), read(last) if upper else None)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bits")
    ap.add_argument("command", type=int)
    ap.add_argument("word", nargs="?", default="")
    ap.add_argument("jobs", nargs="*", type=parse)
    ap.add_argument("--r", type=int, default=0)
    ap.add_argument("--wait", type=int, default=0)
    source = ap.add_mutually_exclusive_group()
    source.add_argument("--program")
    source.add_argument("--weights", type=int, nargs="+", default=[1])
    ap.add_argument("--flip", choices=["generated"])
    ap.add_argument("--steps", type=int, default=8)
    ap.add_argument("--upper", action="store_true", help="run through the third stationary passage")
    ap.add_argument("--backend", default="auto")
    print(replay(**vars(ap.parse_args())))


if __name__ == "__main__":
    main()
