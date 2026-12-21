"""Stationary reception of an oscillator result in a protected counter.

The processor input pins are loaded after compiling the operand, script
and destination. Calibration uses the same packed word as the Lean proof.
Only an explicitly requested diagnostic flip modifies an orbit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
import re

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_majority_shift as shift
from research.general.grid_revisit import grid_revisit_majority_signed as counter
from research.general.grid_revisit import grid_revisit_majority_signed_zero as signed
from research.general.grid_revisit.grid_revisit_majority_word import Word
from research.general.lamp_stop import borrow_script as script
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.transit.west.transit_west import wall, digits

SITES = (30, 118, 214124)
CHART = REPO_ROOT / "Rule30/GridRevisitMajorityHigherShiftStoreChart.lean"


def left(start):
    return digits(wall(0, start-28, 28)[::-1])


def require_runner(backend):
    if backend == "python" or not EXE.is_file():
        raise RuntimeError("build orbit_fast for the protected register")


@lru_cache(maxsize=1)
def certified():
    value = re.search(r"def word : Nat := (0x[0-9a-f]+)", CHART.read_text())
    if value is None:
        raise ValueError("missing packed chart")
    return f"{int(value[1], 16):0{SITES[-1]}b}"[::-1]


def verify_seed(backend="auto"):
    """Independent check of the native scan which suggested the chart."""
    require_runner(backend)
    t = 2*SITES[-1]+4
    row = Row("0", 1, left(1))
    engine, (profile,) = sample(row, [(t, 1-t, SITES[-1])], backend)
    if profile != certified():
        raise AssertionError("native seed trajectory differs from the chart")
    return engine


@lru_cache(maxsize=3)
def rails(backend):
    require_runner(backend)
    probes = [(t, j-3-t, 4) for t in range(32) for j in SITES]
    _, values = sample(Row(certified(), 1, left(1)), probes, backend)
    return tuple(tuple(values[i::len(SITES)]) for i in range(len(SITES)))


@dataclass(frozen=True)
class Entry:
    correction: str
    pairs: tuple[str, ...]
    size: int

    def code(self):
        yield self.correction*2
        for k in range(self.size):
            yield self.pairs[k % len(self.pairs)]


def entry(level, lower, release, travel, backend):
    """Fix the phase by the lower addresses alone, ignoring the new bit."""
    a = rails(backend)
    period = 8 << level
    t = next(t for t in range(release % 4, period, 4)
             if all(a[k][(t+travel) % period][3] == bit for k, bit in enumerate(lower)))
    d = int(a[level][t][3] != a[level][(t+travel) % period][3])
    pairs = tuple(a[level][(t+k) % period][:2] for k in range(period))
    # Go far enough west to meet the carrier proved by Serving.west.
    size = (SITES[level]+26*release)//2+2
    return Entry(str(d), pairs, size)


@dataclass(frozen=True)
class Assembly:
    board: shift.Board
    release: int
    slide: int
    date: int


@lru_cache(maxsize=8)
def install(lower, word, jobs=(), *, r=0, wait=0, program=None, weights=(1,), backend="auto"):
    """Lower operand in increasing address order, followed by a live write."""
    if r < 0 or wait < 0:
        raise ValueError("negative delay")
    level = len(binary(lower))
    if level >= len(SITES):
        raise ValueError("the chart supplies at most two lower addresses")
    if program is None:
        t = 1543+360*len(weights)+768*sum(weights)
    else:
        t = counter.date(len(program))
    release = t+2*r+4+2*len(binary(word))+sum(job.ticks() for job in jobs)
    slide = 28*(release+(4 << level)+wait+1)
    date = slide+SITES[level]
    actions = (Word(word), *jobs, entry(level, lower, release, date-release, backend))
    if program is None:
        q = shift.install(tuple(weights), 2*r+1, actions)
    else:
        q = signed.layout(program, 2*r+1, actions)
    if q.start != t:
        raise AssertionError("incorrect launch date")
    z = date-1-t-(q.origin+2)
    start = q.template.start+z
    size = slide-28*release-start+1
    if size < 1 or q.template.data[:size] != digits(wall(0, start, size)):
        raise AssertionError("incorrect western joint")
    row = Row(q.template.data, start, left(start))
    board = shift.Board(row, tuple(p+z for p in q.pins), t, q.origin+z, q.radius, None)
    return Assembly(board, release, slide, date)


@dataclass(frozen=True)
class Report:
    engine: str
    pins: tuple[int, ...]
    launch: int
    date: int
    failures: tuple[int, ...]
    digits: str
    stages: str
    station: str
    passes: str
    next_pair: str
    gate: str
    counter: tuple[str, ...]


def replay(bits, lower, word, jobs=(), *, r=0, wait=0, program=None, weights=(1,),
           flip=None, steps=8, backend="auto"):
    if len(binary(bits)) != (len(weights) if program is None else len(program)):
        raise ValueError("one bit per command or weight required")
    if steps < 0 or (flip is not None and not 0 <= flip < len(word)):
        raise ValueError("invalid length or edit location")
    h = install(lower, word, tuple(jobs), r=r, wait=wait, program=program,
                weights=tuple(weights), backend=backend)
    row = h.board.row(int(bits[::-1] or "0", 2))
    t, d = h.board.start, h.date
    start = 2*r+2
    end = start+Word(word).ticks()
    path = [(t+k, d-1-t-k, 2) for k in range(end+1)]
    stages = [(t+end, d-t-end, 1)]
    for job in jobs:
        s, p, _ = stages[-1]
        stages.append((s+job.ticks(), p-job.ticks(), 1))
    if stages[-1][0]+1 != h.release:
        raise AssertionError("incorrect release")
    station = (d, -3, 5)
    pair, gate = (d+1, 1, 2), (d+2, 1, 1)
    addresses = SITES[:len(lower)+1]
    passes = [(h.slide+j, 0, 1) for j in addresses]
    registers = [[(d+4*q, j-addresses[-1]-4*q, 1) for j in addresses]
                 for q in range(steps+1)]
    edit = None if flip is None else path[start+2*flip+1][:2]
    windows = sorted(set(path+stages+[station, pair, gate]+passes+[w for group in registers for w in group]))
    engine, raw = sample(row, windows, backend, flip=edit)
    seen = dict(zip(windows, raw, strict=True))
    movement = [seen[w] for w in path]
    active = movement.copy()
    if flip is not None:
        j = start+2*flip+1
        active[j] = str(1-int(active[j][0]))+active[j][1]
    bad = tuple(k for k, (x, y) in enumerate(zip(active, movement[1:]))
                if y != ("01" if x == "00" else "00"))
    digits = "".join(movement[start+2*k+1][0] for k in range(len(word)))
    def read(windows):
        return "".join(seen[w] for w in windows)
    return Report(engine, h.board.pins, t, d, bad, digits, read(stages), seen[station],
                  read(passes), seen[pair], seen[gate], tuple(map(read, registers)))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bits")
    ap.add_argument("lower")
    ap.add_argument("word")
    ap.add_argument("jobs", nargs="*", type=script.parse)
    ap.add_argument("--r", type=int, default=0)
    ap.add_argument("--wait", type=int, default=0)
    source = ap.add_mutually_exclusive_group()
    source.add_argument("--program")
    source.add_argument("--weights", type=int, nargs="+", default=[1])
    ap.add_argument("--flip", type=int)
    ap.add_argument("--steps", type=int, default=8)
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--verify-seed", action="store_true")
    args = ap.parse_args()
    if args.verify_seed:
        print("seed", verify_seed(args.backend))
    del args.verify_seed
    print(replay(**vars(args)))


if __name__ == "__main__":
    main()
