"""A complete moving oscillator scan feeding a fixed all-time detector.

The signed or weighted launch has one raw pin per input. Extra digits
are supplied in diagonal order and may require several initial cells.
No test of the launch result or position of a set digit is used at setup.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_majority_shift as shift
from research.general.grid_revisit import grid_revisit_majority_signed_zero as signed
from research.general.lamp_stop import borrow_dock as dock, borrow_script as script
from research.general.orbits.orbits import EXE, ports, sample
from research.general.rule30.rule30 import binary


@dataclass(frozen=True)
class Word:
    bits: str

    def code(self):
        for q in binary(self.bits):
            yield "11" if q == "0" else "01"
            yield "11"
        yield "11"

    def ticks(self):
        return 2*len(self.bits)+1


@dataclass(frozen=True)
class Report:
    engine: str
    start: int
    origin: int
    begin: int
    trajectory: tuple[str, ...]
    failures: tuple[int, ...]
    digits: str
    memory: str
    states: str
    alarms: tuple[int, ...] | None
    first: int | None


def install(word, jobs, r, weights, program, alarm):
    if r < 0:
        raise ValueError("negative padding")
    actions = (Word(word), *jobs)
    if program is None:
        return shift.install(tuple(weights), 2*r+1, actions, alarm)
    return signed.layout(program, 2*r+1, actions, alarm)


def sites(board, n):
    """Physical sites ordered by digit slot, from east to west."""
    return tuple(board.origin-1-board.start-(2*board.radius+1+4*k) for k in range(n))


def read(board, n, control=0):
    row = board.row(control)
    return "".join(str(row[j]) for j in sites(board, n))


def encode(raw, jobs=(), *, r=0, program=None, weights=(1,), alarm=False):
    """Choose one diagonal digit per initial site, leaving earlier sites unchanged.

    Only tick-zero rows with all controller pins low are inspected. The
    bits between these sites need not be the same for two raw operands.
    """
    n = len(binary(raw))
    word = ["0"]*n
    for j, bit in enumerate(raw):
        board = install("".join(word), tuple(jobs), r, weights, program, alarm)
        i = sites(board, n)[j]
        word[j] = str(board.template[i] ^ int(bit))
    return "".join(word)


def replay(bits, word, jobs=(), *, r=0, program=None, weights=(1,), flip=None,
           alarm=False, scan=False, backend="auto"):
    """Read every beat. A diagnostic flip changes the western output of one slot."""
    if len(binary(bits)) != (len(weights) if program is None else len(program)):
        raise ValueError("one bit per command or weight required")
    if flip is not None and not 0 <= flip < len(word):
        raise ValueError("flip selects a digit of the examined word")
    if alarm and (backend == "python" or (backend == "auto" and not EXE.is_file())):
        raise RuntimeError("use the native runner with the detector")
    if scan and not alarm:
        raise ValueError("scan requires a detector")
    b = install(word, tuple(jobs), r, weights, program, alarm)
    row = b.row(int(bits[::-1] or "0", 2))
    start, origin, begin = b.start, b.origin+2, 1+b.radius
    end = begin+Word(word).ticks()
    path = [(start+t, origin-t, 2) for t in range(end+1)]
    memory = (start, b.origin-2*end, 2*end)
    stages = [(start+end, origin-end+1, 1)]
    for op in jobs:
        t, i, _ = stages[-1]
        stages.append((t+op.ticks(), i-op.ticks(), 1))
    edit = None
    if flip is not None:
        t, i, _ = path[begin+2*flip+1]
        edit = t, i
    alerts = []
    if alarm:
        date = dock.date(b.deadline)
        alerts = [(j, dock.SITE, len(dock.MARKER)) for j in range(date-1, date+2)]
    windows = sorted(set(path+[memory]+stages+alerts))
    engine, values = sample(row, windows, backend, flip=edit)
    seen = dict(zip(windows, values, strict=True))
    q = tuple(seen[w] for w in path)
    # The native runner samples a site just before a requested intervention.
    effective = list(q)
    if flip is not None:
        j = begin+2*flip+1
        effective[j] = str(1-int(q[j][0]))+q[j][1]
    bad = tuple(t for t, (x, y) in enumerate(zip(effective, q[1:]))
                if y != ("01" if x == "00" else "00"))
    digits = "".join(q[begin+2*j+1][0] for j in range(len(word)))
    matches = tuple(w[0] for w in alerts if seen[w] == dock.MARKER) if alarm else None
    first = None
    if scan:
        _, hit = ports(row, dock.MARKER, date+1, 1, backend, site=dock.SITE, flip=edit)
        first = hit[0] if hit is not None else None
    return Report(engine, start, origin, begin, q, bad, digits, seen[memory][::-1],
                  "".join(seen[w] for w in stages), matches, first)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bits")
    ap.add_argument("word")
    ap.add_argument("jobs", nargs="*", type=script.parse)
    ap.add_argument("--r", type=int, default=0)
    ap.add_argument("--raw", action="store_true", help="supply raw initial operand sites")
    src = ap.add_mutually_exclusive_group()
    src.add_argument("--program")
    src.add_argument("--weights", type=int, nargs="+", default=[1])
    ap.add_argument("--alarm", action="store_true")
    ap.add_argument("--scan", action="store_true")
    ap.add_argument("--flip", type=int)
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    args.alarm = args.alarm or args.scan
    if args.raw:
        raw = args.word
        args.word = encode(raw, args.jobs, r=args.r, program=args.program,
                           weights=args.weights, alarm=args.alarm)
        n = len(raw)
        def make(w):
            return install(w, args.jobs, args.r, args.weights, args.program, args.alarm)
        row = make(args.word)
        baseline = read(make("0"*n), n)
        print("pins", sites(row, n), "baseline", baseline, "code", args.word)
        if read(row, n, int(args.bits[::-1] or "0", 2)) != raw:
            raise AssertionError("incorrect raw operand sites")
    del args.raw
    print(replay(**vars(args)))


if __name__ == "__main__":
    main()
