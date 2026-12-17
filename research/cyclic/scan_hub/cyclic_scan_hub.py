"""A generated scan drives independent double writes and Braid Relay into Meter."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.coupler.overview.coupler import WALL
from research.cyclic.scan.cyclic_scan import HEADER, PACKETS, WORDS, labels, match
from research.cyclic.scan_canal.cyclic_scan_canal import LEFT
from research.cyclic.scan_choice.cyclic_scan_choice import panel
from research.cyclic.scan_vote_machine.cyclic_scan_vote_machine import Board
from research.forward_loom_braid.overview.forward_loom_braid import GATES
from research.forward_loom_braid.relay.forward_loom_braid_relay import READ, RESET, TABLE, station
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.register.hidden_tile_register import DRIVE
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.meter.watch_head_canal_meter import RHYTHM, tape


@dataclass(frozen=True)
class Plan:
    pins: str = ""
    ops: tuple = ()
    rounds: tuple = ()

    def __post_init__(self):
        binary(self.pins)
        for f, b in self.ops:
            if f not in range(16) or b not in (0, 1):
                raise ValueError("expected operation from 0 to 15 and a binary pin")
        for m, b in self.rounds:
            if m not in READ or b not in (0, 1):
                raise ValueError("expected relay mode and a binary pin")

    @property
    def shift(self):
        return 7*len(self.pins)+14*len(self.ops)+16*len(self.rounds)+4

    @property
    def ticks(self):
        return 9*len(self.pins)+16*len(self.ops)+29*len(self.rounds)+4


def layout(m, plan, extension=0):
    if min(m, extension) < 0:
        raise ValueError("nonnegative sizes required")
    s = 213+14297*m
    t = s+plan.ticks
    n = t % 34+8*(t//34)+8+26*(extension+1)
    d = 41*n
    return Board(s, n, d, d+31+plan.shift, t, t+72+129*(n-1)+117)


def _load(target, q, width, ticks):
    # The command shield permits any continuation. Use zeros in this inverse.
    bits = word(q, width)
    trace = ""
    for _ in range(ticks):
        trace += str(q & 3)
        q ^= q >> 1 | q >> 2
    return _inverse(target, ticks, trace)[-len(target):]+bits


def prepare(plan, target):
    """Full requested suffix before the final port, including its low guard."""
    if not binary(target).endswith("0"):
        raise ValueError("the outlet needs a low guard")
    x = _inverse(target, 4, "2300")[-len(target):]
    for mode, b in reversed(plan.rounds):
        x = _load(x, READ[mode], 23, 17)
        x = _load(x, RESET+b, 22, 12)
    x += word(18, 8)
    for f, b in reversed(plan.ops):
        x = _inverse(x, 4, "3211")[-len(x):]
        x = _load(x, GATES[f] ^ 1, 22, 12)
        x += word(18+b, 8)
    for b in reversed(plan.pins):
        x = _inverse(x, 9, "030302130")[-len(x):]+word(24652+128*int(b), 16)
    match(len(x), len(target)+plan.shift+plan.ticks, "western extent")
    match(x[-1], "0", "handoff guard")
    return x


@lru_cache(maxsize=8)
def western(q, plan, priority):
    """No scan data, survival bit, intermediate result or halt decision."""
    n = q.width-29-plan.ticks-plan.shift
    if n <= 0:
        raise ValueError("target too small for installation")
    target = (WALL*(1+n//533))[:n][::-1]+panel(priority)
    ready = prepare(plan, target)
    match(len(ready), q.width+1, "scan port")
    return _inverse(ready[:-1], q.s, DRIVE)[-q.width:]


def seed(digits, plan, priority=False, extension=0):
    data = "".join(d+"0" for d in binary(digits))
    q = layout(len(digits), plan, extension)
    body = "".join(PACKETS[int(d)] for d in labels(data)[::-1])
    return Row(western(q, plan, priority)+WORDS[0][-1:]+WORDS[0]*6+body+HEADER,
               42, LEFT, WORDS[0])


@dataclass(frozen=True)
class Result:
    board: Board
    engine: str
    columns: tuple
    braids: tuple
    relays: tuple
    contact: int
    commands: tuple
    first: int | None
    through: int


def windows(q, plan):
    """Supply the precise cell coordinates for observations and interventions."""
    s, j = q.s, q.origin
    flip = {"scan": (s, j)}
    points = {(s, j, 1)}
    for k in range(len(plan.pins)):
        points.add((s, j-16, 17))
        points.update((s+t, j-7, 1) for t in range(10))
        flip[f"early{k}"] = (s+2, j-7)
        flip[f"late{k}"] = (s+9, j-7)
        s, j = s+9, j-7
    for k in range(len(plan.ops)):
        points.update(((s, j-30, 31), (s+12, j-18, 9), (s+16, j-14, 1)))
        s, j = s+16, j-14
    for k in range(len(plan.rounds)):
        points.update(((s, j-8, 9), (s+12, j-18, 15), (s+29, j-16, 1)))
        flip[f"saved{k}"] = (s+12, j-5)
        flip[f"pin{k}"] = (s+12, j-18)
        flip[f"live{k}"] = (s+29, j-16)
        s, j = s+29, j-16
    points.update(((s, j-8, 9), (s+4, q.station+1, 31)))
    match((s+4, j-4), (q.decision, q.station+31), "end of program")
    return points, flip


def gates(plan, rows, s, j, data, edits=()):
    """Check the sampled cells. A requested edit takes effect after sampling."""
    columns, braids, relays = [], [], []
    match(int(rows[s, j, 1]), data, "scan bit")
    raw_latch = str(data)
    d = data ^ ("scan" in edits)
    for k, pin in enumerate(map(int, plan.pins)):
        z = rows[s, j-16, 17]
        after = pin ^ (f"early{k}" in edits)
        raw = "".join(rows[s+t, j-7, 1] for t in range(10))
        match(z[-1], raw_latch, ("Duet latch", k))
        match(z[:16], word(24652+128*pin, 16), ("pin word", k))
        match(raw[:3], "00"+str(pin), ("first write", k))
        match(raw[3:9], "011110" if after else "100110", ("reset", k))
        match(raw[-1], str(d ^ after), ("rewrite", k))
        columns.append((s, j-7, raw))
        raw_latch = raw[-1]
        d = int(raw_latch) ^ (f"late{k}" in edits)
        s, j = s+9, j-7
    for k, (f, pin) in enumerate(plan.ops):
        z = rows[s, j-30, 31]
        match(z[-1], raw_latch, ("Braid latch", k))
        match(z[:30], word(GATES[f] ^ 1, 22)+word(18+pin, 8), ("braid input", k))
        out = f >> (2*d+pin) & 1
        match(rows[s+12, j-18, 9], word(19+256*out, 9), ("braid write", k))
        match(rows[s+16, j-14, 1], str(out), ("braid drain", k))
        braids.append((s, j, d, pin, out))
        raw_latch, d = str(out), out
        s, j = s+16, j-14
    for k, (mode, pin) in enumerate(plan.rounds):
        z = rows[s, j-8, 9]
        match(z, word(18, 8)+raw_latch, ("relay packet", k))
        saved = rows[s+12, j-18, 15]
        match(saved, station(d, pin), ("regeneration", k))
        a = int(saved[13]) ^ (f"saved{k}" in edits)
        b = int(saved[0]) ^ (f"pin{k}" in edits)
        out = TABLE[mode] >> (2*a+b) & 1
        match(rows[s+29, j-16, 1], str(out), ("relay result", k))
        relays.append((s+12, j-18, a, b, mode, out))
        raw_latch = str(out)
        d = out ^ (f"live{k}" in edits)
        s, j = s+29, j-16
    match(rows[s, j-8, 9], word(18, 8)+raw_latch, "last packet")
    return tuple(columns), tuple(braids), tuple(relays), 1-d


def replay(digits, plan, *, priority=False, extension=0, edits=(), backend="auto"):
    """Only the raw orbit is used for observations, including every detector tick."""
    q = layout(len(digits), plan, extension)
    points, flip = windows(q, plan)
    if not set(edits) <= set(flip) or len(set(edits)) != len(edits):
        raise ValueError("select distinct existing writes or relay pins")
    end = q.normal+73
    requests = sorted(list(points)+[(t, -26, 32 if t % 26 in (0, 19) else 1)
                                    for t in range(end+1)])
    engine, views = sample(seed(digits, plan, priority, extension), requests, backend,
                           flips=sorted(flip[key] for key in edits))
    rows, states, history = {}, {}, []
    for key, view in zip(requests, views):
        u, i, w = key
        if i != -26:
            rows[key] = view
        else:
            history.append(view[0])
            if w == 32:
                states[u] = tape(view), view[-1]
    clock = "".join(history)
    match(len(clock), end+1, "full clock")
    first = clock.find("00")+1 or None
    match(next((i for i, x in enumerate(clock) if x != RHYTHM[i % 13]), None), first,
          "first missing high")
    columns, braids, relays, port = gates(plan, rows, q.s, q.origin, int("1" in digits), edits)
    match(rows[q.decision, q.station+1, 31], panel(priority)+str(port), "Coupler")
    trigger = q.normal-26*int(priority)
    fires = bool(priority or not port)
    match(first, trigger+73 if fires else None, "first 00")
    for u in range(0, trigger, 26):
        match(states[u], ("1", "1"), ("singleton", u))
        match(states[u+19][0], "11", ("pair", u))
    tail = tuple((trigger+i, *states[trigger+i]) for i in (0, 19, 26, 45))
    match([w for _, w, _ in tail], ["1", "10", "0", ""] if fires else ["1", "11"]*2,
          "last commands")
    match(int(tail[0][2]), int(not fires), "actual append operand")
    return Result(q, engine, columns, braids, relays, port, tail, first, end)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("digits", nargs="?", default="1")
    p.add_argument("--pins", default="101")
    p.add_argument("--ops", default="6:1", help="comma-separated table:bit pairs")
    p.add_argument("--rounds", default="nor:0,keep:0", help="comma-separated mode:bit pairs")
    p.add_argument("--edit", action="append", default=[])
    p.add_argument("--priority", action="store_true")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()

    def pairs(s, key):
        return tuple((key(a), int(b)) for x in s.split(",") if x for a, b in [x.split(":")])

    plan = Plan(args.pins, pairs(args.ops, int), pairs(args.rounds, str))
    z = replay(args.digits, plan, priority=args.priority, edits=args.edit, backend=args.backend)
    print(f"{z.engine} through tick {z.through}")
    for t, j, values in z.columns:
        print(f"Tick {t}    site {j}    {values}")
    for t, j, a, b, d in z.braids:
        print(f"Tick {t}    Braid at {j} reads {a} {b} and writes {d}")
    for t, j, a, b, m, d in z.relays:
        print(f"Tick {t}    Relay at {j} reads {a} {b} in {m} and writes {d}")
    print(f"Tick {z.board.decision}    contact reads {z.contact}")
    for u, w, b in z.commands:
        print(f"Tick {u}    queue {w!r}    site +5 reads {b}")
    print(f"First 00 ends at −26 on tick {z.first}")
