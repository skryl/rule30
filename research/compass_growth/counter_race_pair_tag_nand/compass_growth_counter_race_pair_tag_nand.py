"""Two independent suffix bits, a returning cyclic tag pair and a fixed alarm.

The constructor accepts an ordinary binary input. It uses one independent
argument for each side of the initial row, without executing a tag rule.
The detector sees every raw tick. Source checking is a separate final pass.
"""

import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit, upper
from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import start
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse
from research.compass_growth.counter_race_pair_tag.compass_growth_counter_race_pair_tag import changed, first_suffix, wire
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("0", "11", ""))
PAIRS = ("00", "01", "10", "11")


def tape(n, pair):
    if n < 0 or pair not in PAIRS:
        raise ValueError("expected nonnegative n and a binary pair")
    return "001"*(26*(n+1))+pair


def parse(word):
    n, pair = len(word)//78-1, word[-2:]
    if n < 0 or pair not in PAIRS or tape(n, pair) != word:
        raise ValueError("expected (001)^(26(n+1)) followed by two bits")
    return n, pair


@lru_cache(maxsize=32)
def western(n, x):
    """Put x at site 8 at the first data command using only negative sites.

    The first four diagonal columns come from the original western launch.
    The six extra pairs of the common inverse boundary alternate 10 and 01.
    Carry these boundary histories backwards using Rule 30's left inverse.
    """
    t = first_suffix(n)
    m, lo = t-6, start(n+1)
    edge = 6-m
    data = bytearray(-lo)
    for j in range(edge+1, 0):
        data[j-lo] = 48+bit(12+j)
    a, b = (sum(bit(12+edge+k+40*u) << u for u in range(m)) for k in (1, 2))
    prior = Inverse(m, a, b)
    for j in range(edge, edge-4, -1):
        data[j-lo] = 48+prior.column(1 if j == edge else bit(129+j+m))
    a, b = prior.a, prior.b
    for u in range(6):
        a |= (1-u % 2) << (m+u)
        b |= (u % 2) << (m+u)
    probe = Inverse(t, a, b)
    for j in range(8-t, lo-1, -1):
        data[j-lo] = 48+probe.column(int(x) if j == 8-t else bit(12+40*t+j))
    return data.decode("ascii")


def eastern(n, y):
    """The second bit is one initial pin on a fixed periodic field."""
    data = upper(n+2)
    if data[wire(n)] != "0":
        raise AssertionError("initial eastern pin")
    return changed(data, wire(n)) if y == "1" else data


@lru_cache(maxsize=32)
def encode(word):
    n, (x, y) = parse(word)
    return Row(western(n, x)+eastern(n, y), start(n+1), LEFT)


def inv(v):
    return "0" if v == "1" else "1"


def active(phase, prev, cells):
    """Recover a whole active tape from raw sites 6 through 11.

    The phase-2 table also uses sites 6 and 10 from the previous tick.
    There is no prior decoded tape, length or program argument.
    """
    six, _, eight, nine, ten, eleven = cells
    if phase == 0:
        if six == "1":
            return eight
        return eight+str(int("1" in (ten, eleven))) if nine == "1" else ""
    if phase == 1:
        if six == "0":
            return eight
        return inv(ten)+("0" if nine == "0" else "")
    if prev[0] == "0":
        return ""
    if eight == "1":
        return inv(eight)+(2*inv(nine) if nine == "0" else "")
    return "" if prev[4] == "1" else 2*inv(eight)


class Read(NamedTuple):
    tick: int
    phase: int
    head: str
    cells: str
    decoded: str


class Trace(NamedTuple):
    backend: str
    reads: tuple
    first: int | None
    column: int | None
    spatial: int | None


class Trial(NamedTuple):
    trace: Trace
    edits: tuple
    empty: int | None
    writes: tuple
    through: int


def observe(row, through, backend="auto", edits=()):
    """Run an ordinary exact cone. The only optional interventions are flips."""
    name, rows = sample(row, ((t, -2, 14) for t in range(through+1)), backend, flips=edits)
    for t, i in edits:
        rows[t] = changed(rows[t], i+2)  # the backend samples before the flip
    column = spatial = first = None
    warn = False
    history = ""
    prev = ""
    reads = []
    for t, raw in enumerate(rows):
        history = history[-2:]+raw[6]
        if column is None and history == "111":
            column = t
        if spatial is None and raw[:4] == "0011":
            spatial = t
        cells = raw[8:]
        if first is None and (warn or history == "111" or cells == "010000"):
            first = t
        warn = raw[7:13] == "111011"
        p = (t-9) % 11
        if t >= 9 and p < 3:
            head = cells[2]
            if p == 1 and cells[0] == "1":
                head = inv(cells[4])
            if p == 2:
                head = inv(cells[2])
            reads.append(Read(t, p, head, cells, active(p, prev, cells)))
        prev = cells
    return Trace(name, tuple(reads), first, column, spatial)


def check(word, out, edits):
    """Compare the recorded raw reads with the ordinary cyclic tag source."""
    q = word
    writes = []
    for i, r in enumerate(out.reads):
        if (r.tick, 10) in edits or (r.tick, 11) in edits:
            if q != "10" or r.phase:
                raise AssertionError(("second bit", r, q))
            q = "11"
        if (r.tick, 8) in edits:
            if q != "11" or r.phase:
                raise AssertionError(("first bit", r, q))
            q = "01"
        if i % 3 != r.phase or (i >= len(word)-2 and r.decoded != q):
            raise AssertionError(("active tape", i, r, q))
        if not q:
            return r.tick, tuple(writes)
        if r.head != q[0]:
            raise AssertionError(("head", i, r, q))
        extra = PROGRAM.rules[r.phase] if r.head == "1" else ""
        if extra:
            writes.append((r.tick, extra))
        q = q[1:]+extra
    return None, tuple(writes)


def replay(n, pair, laps=4, backend="auto", *, raise_y=None, drop=None):
    word = tape(n, pair)
    if laps < 1:
        raise ValueError("choose at least one lap")
    edits = []
    t = first_suffix(n)
    if raise_y is not None:
        if pair != "10" or raise_y not in (10, 11):
            raise ValueError("raise the second bit of 10 using site 10 or 11")
        edits.append((t, raise_y))
    if drop is not None:
        if drop < 0 or (pair != "11" and raise_y is None):
            raise ValueError("change the first bit only on a live pair")
        edits.append((t+11*drop, 8))
    edits = tuple(edits)
    through = t+11*max(laps, (drop or 0)+1)+32
    trace = observe(encode(word), through, backend, edits)
    empty, writes = check(word, trace, edits)
    if drop is not None:
        u = t+11*drop
        expected = u+13, u+13, u+17
    elif raise_y is not None or pair == "11":
        expected = None, None, None
    elif pair == "10":
        expected = t+11, t+24, t+28
    else:
        expected = t+(2 if pair == "00" else 13), t+13, t+17
    if empty != trace.first or (trace.first, trace.column, trace.spatial) != expected:
        raise AssertionError(("alarms", empty, trace[2:], expected))
    return Trial(trace, edits, empty, writes, through)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("pair", choices=PAIRS)
    cli.add_argument("--laps", type=int, default=4)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--raise-y", type=int, choices=(10, 11))
    cli.add_argument("--drop", type=int)
    args = cli.parse_args()
    trial = replay(args.n, args.pair, args.laps, args.backend, raise_y=args.raise_y, drop=args.drop)
    print("edits", trial.edits, "through", trial.through)
    print("writes", len(trial.writes), "first", trial.writes[:8])
    for r in trial.trace.reads:
        if r.tick >= first_suffix(args.n) and r.tick <= first_suffix(args.n)+24:
            print("tick", r.tick, "phase", r.phase, "6..11", r.cells, "tape", r.decoded or "empty")
        if r.tick == trial.empty:
            break
    print("empty", trial.empty, "first", trial.trace.first,
          "site 4 triple", trial.trace.column, "0011", trial.trace.spatial)
