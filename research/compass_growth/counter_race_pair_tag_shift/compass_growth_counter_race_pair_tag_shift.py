"""An unbounded number of generated 10 pairs and a stationary phase change.

Every read comes from the same nine sites of an exact Rule 30 cone.
The passive observer has no tick, table, input or queue argument.
The source checker runs only after all raw samples have been recorded.
"""

import argparse
from collections import deque
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit, lower, start, upper
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("10", "10", "", "10"))


def block(n):
    return 13*(n+1)-2


def tape(n, marker=None):
    if n < 0 or (marker is not None and not 0 <= marker <= n):
        raise ValueError("expected n >= 0 and a marker in 0..n, if present")
    word = "10"*(2*block(n))
    if marker is None:
        return word
    i = 4*block(marker)
    return word[:i]+"0"+word[i:]


def parse(word):
    n = (word.count("1")//2+2)//13-1
    i = 0
    while word[i:i+2] == "10":
        i += 2
    marker = None if i == len(word) else (i//4+2)//13-1
    if tape(n, marker) != word:
        raise ValueError("expected a permitted run of 10 pairs with at most one extra zero")
    return n, marker


@lru_cache(maxsize=32)
def raw(word):
    """The unprepared board, with one strip per input parameter."""
    n, k = parse(word)
    left = start(n+1)
    end = 0 if k is None else start(k+1)
    west = "".join(str(bit(12+i)) for i in range(left, end))
    if k is not None:
        west += lower(k+1)
    return Row(west+upper(2*(n+1)), left, LEFT)


@lru_cache(maxsize=32)
def encode(word):
    """The same 97 preparatory updates on every input, with fixed exterior phase."""
    z = raw(word)
    left = z.start-208
    _, (data,) = sample(z, [(97, left, len(z.data)+208+97)], "python")
    return Row(data, left, LEFT)


def pulse(cells):
    if cells[:5] in ("11001", "01111"):
        return 1
    if cells[:5] in ("00111", "01000"):
        return 2
    return 0


def observe(cells):
    """On sites 3 through 11, return the pulse, head and empty signal."""
    return pulse(cells), "1" if cells[5] == "0" else "0", cells[3:] == "010000"


class Trace(NamedTuple):
    backend: str
    rows: tuple
    reads: tuple
    first: int | None


class Read(NamedTuple):
    tick: int
    pulse: int
    head: str
    empty: bool


class Trial(NamedTuple):
    trace: Trace
    edits: tuple
    consumed: tuple
    writes: tuple
    removed: tuple | None
    empty: int | None


def watch(row, through, backend="auto", edits=()):
    """Check every raw tick, including those between commands."""
    name, data = sample(row, ((t, 3, 9) for t in range(through+1)), backend, flips=edits)
    for t, site in edits:
        if 0 <= t <= through and 3 <= site < 12:
            i = site-3
            data[t] = data[t][:i]+str(1-int(data[t][i]))+data[t][i+1:]
    first = None
    reads = []
    for t, cells in enumerate(data):
        gate, head, empty = observe(cells)
        if first is None and empty:
            first = t
        if gate and (first is None or t <= first):
            reads.append(Read(t, gate, head, empty))
    return Trace(name, tuple(data), tuple(reads), first)


def check(word, trace, edits, remove):
    """Run the ordinary FIFO, annotating bits with their actual origins.

    Original input origins are (-1,index). A generated item has origin
    (write tick,index in appendant). The separately inserted zero uses
    (-2,0). Origin tags have no influence on any automaton sample.
    """
    q = deque((v, (-1, i)) for i, v in enumerate(word))
    consumed, writes = [], []
    removed = None
    changed = False
    for i, r in enumerate(trace.reads):
        if r.tick != 11*(i//2)+i % 2 or r.pulse != i % 2+1:
            raise AssertionError(("clock", i, r))
        if edits and not changed and edits[0][0] < r.tick:
            if remove:
                value, removed = q.popleft()
                if value != "0":
                    raise AssertionError(("pending item", value))
            else:
                q.appendleft(("0", (-2, 0)))
            changed = True
        if not q:
            if not r.empty:
                raise AssertionError(("empty", r))
            return tuple(consumed), tuple(writes), removed, r.tick
        value, origin = q.popleft()
        if r.empty or value != r.head:
            raise AssertionError(("head", i, r, value))
        if r.pulse == 2 and trace.rows[r.tick][7] == r.head:
            raise AssertionError(("second wire", i, r))
        consumed.append((r.tick, value, origin))
        app = PROGRAM.rules[i % 4] if value == "1" else ""
        if app:
            writes.append((r.tick, app))
            q.extend((v, (r.tick, j)) for j, v in enumerate(app))
    if trace.first is not None:
        raise AssertionError(("off-clock alarm", trace.first))
    return tuple(consumed), tuple(writes), removed, None


def replay(n, marker=None, laps=20, backend="auto", *, insert=None, remove=False):
    word = tape(n, marker)
    if laps < 0:
        raise ValueError("negative observation window")
    if insert is not None and (marker is not None or not 0 <= insert < 2*block(n)):
        raise ValueError("insert after one phase-0 write on an unmarked input")
    if remove and marker is None:
        raise ValueError("remove only at an existing shift")
    edits = ()
    if insert is not None:
        edits = ((22*insert+2, 11),)
    elif remove:
        edits = ((22*block(marker)+2, 11),)
    through = 44*block(n)+11*laps
    trace = watch(encode(word), through, backend, edits)
    log = check(word, trace, edits, remove)
    expected = 44*block(n) if remove or (marker is None and insert is None) else None
    if trace.first != expected or log[-1] != expected:
        raise AssertionError(("alarm", expected, trace.first, log[-1]))
    return Trial(trace, edits, *log)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("--marker", type=int)
    cli.add_argument("--insert", type=int)
    cli.add_argument("--remove", action="store_true")
    cli.add_argument("--laps", type=int, default=20)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    trial = replay(args.n, args.marker, args.laps, args.backend,
                   insert=args.insert, remove=args.remove)
    print("edits", trial.edits, "through", len(trial.trace.rows)-1)
    print("reads", len(trial.consumed), "appends", len(trial.writes), "removed", trial.removed)
    print("first eight generated reads", [r for r in trial.consumed if r[2][0] >= 0][:8])
    if args.marker is not None:
        turn = 22*block(args.marker)
        for t in (turn, turn+1, turn+2, turn+11):
            print("tick", t, "3..11", trial.trace.rows[t])
    print("first empty", trial.empty, "alarm", trial.trace.first)
