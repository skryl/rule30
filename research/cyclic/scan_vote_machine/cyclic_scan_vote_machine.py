"""An actual cyclic tag input drives a stationary three-input majority receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.coupler.overview.coupler import WALL
from research.cyclic.scan.cyclic_scan import HEADER, PACKETS, WORDS, labels, match
from research.cyclic.scan_canal.cyclic_scan_canal import LEFT
from research.cyclic.scan_choice.cyclic_scan_choice import panel
from research.cyclic.scan_vote.cyclic_scan_vote import commands, header, prepare
from research.hidden_tile.register.hidden_tile_register import DRIVE
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.meter.watch_head_canal_meter import RHYTHM, tape

PROGRAM = Program(("", "10000", "10000", "1", "1"))


def parse(word):
    if (len(binary(word)) % 5 or not word.startswith("000") or
            any(word[i:i+5] not in ("00000", "01000") for i in range(5, len(word), 5))):
        raise ValueError("expected 000AB followed by any number of 0d000 records")
    return int(word[3]), int(word[4]), word[6::5]


def source(word):
    """Run the literal tag program, recording the first generated tape."""
    parse(word)
    seen = set()
    queued = None
    for t, (phase, w) in enumerate(PROGRAM.states(word, 2*len(word)+15)):
        if t < len(word):
            continue
        if t == len(word):
            match(phase, 0, "phase after first pass")
            queued = w
        if not w or (phase, w) in seen:
            return queued, not w
        seen.add((phase, w))
    raise AssertionError("no source repeat or halt")


@dataclass(frozen=True)
class Board:
    s: int
    n: int
    station: int
    origin: int
    decision: int
    normal: int

    @property
    def width(self):
        return self.origin-1-self.s-42


def layout(m, k, extension=0):
    if min(m, k, extension) < 0:
        raise ValueError("nonnegative sizes required")
    s = 213+14297*m
    t = s+15*k
    n = t % 34+8*(t//34)+8+26*(extension+1)
    d = 41*n
    return Board(s, n, d, d+31+15*k, t, t+72+129*(n-1)+117)


@lru_cache(maxsize=8)
def western(q, pins, priority):
    """The payload is completely absent from this preparation."""
    count = q.width-29
    target = (WALL*(1+count//533))[:count][::-1]+panel(priority)[:29]
    return _inverse(prepare(pins, target), q.s, DRIVE)[-q.width:]


def seed(digits, pins, priority=False, extension=0):
    data = "".join(d+"0" for d in binary(digits))
    q = layout(len(digits), len(pins), extension)
    body = "".join(PACKETS[int(d)] for d in labels(data)[::-1])
    return Row(western(q, tuple(pins), priority)+WORDS[0][-1:]+WORDS[0]*6+body+HEADER,
               42, LEFT, WORDS[0])


@dataclass(frozen=True)
class Result:
    board: Board
    engine: str
    queued: str
    history: tuple
    output: int
    commands: tuple
    first: int | None
    through: int


def replay(word, *, extra="", priority=False, edit=None, extension=0, backend="auto"):
    """Observe all gate rows and every detector tick on one cone.

    Extra voter pairs and the priority override are optional hardware
    experiments, separate from the ordinary source reduction.
    """
    a, b, digits = parse(word)
    pins = ((a, b),)+commands(extra)
    q = layout(len(digits), len(pins), extension)
    j, s = q.origin, q.s
    flips = {None: [], "a": [(s, j-13)], "b": [(s, j-10)], "scan": [(s, j)]}
    if edit not in flips:
        raise ValueError("unknown edit")
    checks = [(s+15*i, j-15*i-32, 33) for i in range(len(pins))]
    checks += [(q.decision, q.station+1, 31)]
    end = q.normal+73
    requests = sorted(checks+[(u, -26, 32 if u % 26 in (0, 19) else 1)
                              for u in range(end+1)])
    engine, views = sample(seed(digits, pins, priority, extension), requests, backend,
                           flips=flips[edit])
    gates, states, history = {}, {}, []
    for key, view in zip(requests, views):
        u, i, w = key
        if i != -26:
            gates[key] = view
        else:
            history.append(view[0])
            if w == 32:
                states[u] = tape(view), view[-1]
    clock = "".join(history)
    match(len(clock), end+1, "full clock")
    first = clock.find("00")+1 or None
    match(next((i for i, x in enumerate(clock) if x != RHYTHM[i % 13]), None), first,
          "first missing high")

    path = []
    value = int("1" in digits)
    for i, (x, y) in enumerate(pins):
        row = gates[checks[i]]
        match(int(row[::-1], 2), header(x, y, value), ("fresh voter", i))
        votes = [int(row[k]) for k in (19, 22, 32)]
        path.append(tuple(votes))
        if i == 0 and edit is not None:
            votes[("a", "b", "scan").index(edit)] ^= 1
        value = int(sum(votes) >= 2)
    result = gates[checks[-1]]
    match(result, panel(priority)+str(value), "Coupler and live vote")
    trigger = q.normal-26*int(priority)
    fires = bool(priority or not value)
    queued, halted = source(word)
    if not priority and edit is None and not extra:
        match(fires, halted, "source reduction")
    match(first, trigger+73 if fires else None, "first 00")
    for u in range(0, trigger, 26):
        match(states[u], ("1", "1"), ("singleton", u))
        match(states[u+19][0], "11", ("pair", u))
    tail = tuple((trigger+i, *states[trigger+i]) for i in (0, 19, 26, 45))
    match([w for _, w, _ in tail], ["1", "10", "0", ""] if fires else ["1", "11"]*2,
          "last commands")
    match(int(tail[0][2]), int(not fires), "actual append operand")
    return Result(q, engine, queued, tuple(path), value, tail, first, end)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="0000101000")
    p.add_argument("--edit", choices=("a", "b", "scan"))
    p.add_argument("--priority", action="store_true")
    p.add_argument("--extra", default="", help="additional pairs for relay trials")
    p.add_argument("--extension", type=int, default=0)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    z = replay(**vars(args))
    print(f"{z.engine} through tick {z.through}, source first tape {z.queued!r}")
    q = z.board
    for i, (a, b, e) in enumerate(z.history):
        j = q.origin-15*i
        print(f"Tick {q.s+15*i}    {j-13} reads {a}    {j-10} reads {b}    {j} reads {e}")
    print(f"Tick {q.decision}    site {q.station+31} reads {z.output}")
    for u, w, b in z.commands:
        print(f"Tick {u}    queue {w!r}    site +5 reads {b}")
    print(f"First 00 ends at −26 on tick {z.first}")
