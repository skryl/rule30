"""Shared generated command with arbitrarily many preceding writes.

Source and schedule are checked directly. The numerical Rule 30 checks
cover the entire moving suffix from the shared raw cell eastwards and a
separate finite sender cone. Lean proves their mounting, the fixed report
and the infinite negative. The diagnostic flip is never part of the run.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from subprocess import check_output

from research.compass.tally.compass_tally import evolve
from research.copper.pad.copper_pad import predecessor
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE, STOCK
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


PROGRAM = Program(("111111", "", "11", "", "", "01"))
HEADER = int("".join(PROGRAM.rules)[::-1], 2)
P = 384


@dataclass(frozen=True)
class Launch:
    word: str
    command: int
    tape: str
    tick: int
    drained: int | None
    links: int
    due: int


def source(n, b):
    """Check all source steps through the short input's first empty."""
    if n < 0 or b not in (0, 1):
        raise ValueError("expected a nonnegative size and a bit")
    b = int(b)
    head = "0010" + "010000"*(2*n)
    word = head + "10"*b
    k = 6 + 12*n
    finish = k + 6*n + 2
    states = list(PROGRAM.states(word, finish))
    if len(states) != finish+1:
        raise AssertionError("premature empty")
    for i in range(2*n):
        j = 5 + 6*i
        p, w = states[j]
        if p != 5 or w[0] != "1" or states[j+1] != (0, w[1:]+"01"):
            raise AssertionError("missing write")
    tape = str(b)+"1"+"01"*(2*n)
    if states[k] != (0, tape) or states[k+1] != (1, tape[1:]+"111111"*b):
        raise AssertionError("wrong generated decision")
    if bool(states[-1][1]) != bool(b):
        raise AssertionError("wrong final state")
    tick = P*(age(k, tape)-age(0, word))
    empty = P*(age(finish, "")-age(0, head))
    links = max(tick+1, (empty-tick+56)//129)
    due = tick+72+129*links
    if due < empty or (n > 0 and n % 7 == 0 and due != empty):
        raise AssertionError("alarm schedule")
    return Launch(word, k, tape, tick, None if b else empty, links, due)


def pair(a, b, ticks, binary=None):
    """Run both suffixes for every tick, with optional native acceleration."""
    if binary is None:
        return evolve(a, ticks), evolve(b, ticks)
    result = check_output([Path(binary).resolve()], text=True, input=f"{a} {b} {ticks}\n")
    u, v = map(int, result.split())
    return u, v


def run_suffix(n=0, binary=None):
    """Exact moving suffix. No modular period reduction, even at n=1."""
    if n not in (0, 1) or (n == 1 and binary is None):
        raise ValueError("64-cell check supports n=0 and native n=1")
    short, long = source(n, 0), source(n, 1)
    if (short.tick, short.links) != (long.tick, long.links):
        raise AssertionError("different physical schedules")
    k = short.command
    base = (HEADER << 54) | sum(((COLUMNS[i] >> PHASE) & 1) << (53-i) for i in range(54))
    phase = pair(base, base, P << k, binary)[0]
    changed = base ^ pair(phase, phase, P << k, binary)[0]
    ray = changed.bit_length()-1
    if not 0 <= ray < 54:
        raise AssertionError("tap outside the checked suffix")
    bias = 0 if (phase >> ray) & 1 else 2 << k
    root = base >> ray
    a = pair(root, root, P*(bias+age(0, short.word)), binary)[0]
    b = pair(root, root, P*(bias+age(0, long.word)), binary)[0]
    if a ^ b != 1 or a >> (54-ray) != HEADER:
        raise AssertionError("bad input calibration")
    x, y = pair(a, b, short.tick, binary)
    if x ^ y != 1 or x & 1 or x >> (54-ray) != HEADER:
        raise AssertionError("generated contact")
    return ray-54, (a, b), (x, y)


def verify_zero(ray, initial, final, backend="auto"):
    """Independent orbit_fast checks of both full retained suffixes at n=0."""
    if not EXE.is_file() or backend == "python":
        raise ValueError("build orbit_fast for this independent check")
    width = 10-ray
    for b in (0, 1):
        date = source(0, b).tick
        row = Row(f"{initial[b]:0{width}b}"[::-1], ray)
        windows = [(t, ray+t, width) for t in (0, P << 7, date)]
        mode, words = sample(row, windows, backend)
        if tuple(int(w[::-1], 2) for w in words) != (initial[b], initial[1-b], final[b]):
            raise AssertionError("independent moving suffix disagreement")
    return mode


def replay(contact, *, links=2, lead=96, backend="auto", edit=False):
    """Rewind a finite cone of the common contact and run it independently.

    Here the receiver is only 'links' stations away to keep the replay
    short. The real station in the Encoding is much farther downstream.
    """
    if contact < 1 or links < 0 or lead < 0:
        raise ValueError("expected a nonblank suffix and nonnegative parameters")
    port = 41*links
    report = 72+129*links
    # Include the left edge of every post-contact detector light cone.
    target = [COLUMNS[i % len(COLUMNS)] >> PHASE & 1
              for i in range(port+report, -1, -1)]
    target.extend((STOCK >> i) & 1 for i in range(30))
    target.extend((contact >> i) & 1 for i in range(contact.bit_length()))
    data = target
    for _ in range(lead):
        data = predecessor(data)
    row = Row("".join(map(str, data)), -report-lead)
    detector = [(t+lead, 0, 2) for t in range(report+1)]
    check = lead, -report, len(target)
    times = [check] + detector
    mode, words = sample(row, times, backend, flip=(lead, port+31) if edit else None)
    if words[0] != "".join(map(str, target)):
        raise AssertionError("failed to reconstruct the complete contact cone")
    hits = tuple(i for i, w in enumerate(words[1:]) if w == "01")
    if hits != (() if (contact & 1) ^ edit else (report,)):
        raise AssertionError("wrong local delivery")
    return mode, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_march.cpp")
    args = parser.parse_args()
    for size in range(2 if args.native else 1):
        ray, starts, ends = run_suffix(size, args.native)
        print("moving suffix", size, ray, starts, ends)
        if size == 0 and EXE.is_file():
            print("independent n=0", verify_zero(ray, starts, ends))
        for bit in (0, 1):
            print(source(size, bit))
            print("cone", replay(ends[bit]), "diagnostic", replay(ends[bit], edit=True))
    for size in (7, 14):
        print("simultaneous", size, source(size, 0).due)
