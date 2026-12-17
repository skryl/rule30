"""Run the (11,00) FIFO scan straight into a live stationary Canal Meter."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.coupler.overview.coupler import STOCK, WALL
from research.cyclic.scan.cyclic_scan import (
    HEADER, PACKETS, WORDS, first, fresh, labels, match, next_tape, occupied, pairs, raw_slots,
)
from research.hidden_tile.register.hidden_tile_register import DRIVE
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET
from research.watch_head_canal.meter.watch_head_canal_meter import RHYTHM, tape

LEFT = "".join(str(x >> 11 & 1) for x in COLUMNS)
PANEL = f"{STOCK:030b}"[::-1]


@dataclass(frozen=True)
class Layout:
    stage: int
    links: int
    contact: int
    release: int

    @property
    def laps(self):
        return self.release//26

    @property
    def cut(self):
        return self.contact-1-self.stage

    @property
    def shift(self):
        return self.contact-147


def layout(m, extension=0):
    if m < 0 or extension < 0:
        raise ValueError("expected nonnegative size and extension")
    s = 213+14297*m
    n = s % 34+8*(s//34)+8+26*extension
    return Layout(s, n, 41*n+31, s+72+129*(n-1)+117)


@lru_cache(maxsize=8)
def western(board):
    """At fixed size the inverse is common to all source inputs."""
    width = board.cut-42
    # The desired row ends just before the zero guard at contact−1.
    # Rewinding the rightmost width bits never inspects a bit farther west.
    count = width-29
    target = (WALL*(1+count//533))[:count][::-1]+PANEL[:29]
    return _inverse(target, board.stage, DRIVE)[-width:]


def seed(word, extension=0):
    board = layout(len(pairs(word)), extension)
    stock = WORDS[0][-1:]+WORDS[0]*6
    data = "".join(PACKETS[int(v)] for v in labels(word)[::-1])
    return Row(western(board)+stock+data+HEADER, 42, LEFT, WORDS[0])


@dataclass(frozen=True)
class Result:
    board: Layout
    engine: str
    pending: str
    read: str
    generated: int
    commands: tuple
    first_low_pair: int | None
    through: int


def replay(word, extension=0, *, edit=None, backend="auto"):
    """Sample every tick of the −26 alarm and every command on one cone.

    Optional diagnostics change one actual bit after that tick's samples.
    All queries, including both possible branches, depend only on length.
    """
    m = len(pairs(word))
    q = layout(m, extension)
    s, a, t = q.stage, q.contact, q.release
    flips = {None: [], "contact": [(s, a)], "operand": [(t, 5)]}
    if edit not in flips:
        raise ValueError("unknown diagnostic edit")
    stop = t+73
    checks = [(s, a-30, 31), (t-117, 42, 16)]
    for i in range(m):
        for j in raw_slots(m, i, fresh(m)):
            checks.append((fresh(m), q.shift+j, 3))
        for u in (first(m, i), first(m, i)+510):
            checks.extend([(u, q.shift-2, 3), (u+6, q.shift-2, 1)])
    requests = sorted(checks+[(u, -26, 32 if u % 26 in (0, 19) else 1) for u in range(stop+1)])
    engine, views = sample(seed(word, extension), requests, backend, flips=flips[edit])

    landmarks, commands = {}, {}
    history = []
    for key, view in zip(requests, views):
        u, i, width = key
        if i != -26:
            landmarks[key] = view
            continue
        history.append(view[0])
        if width == 32:
            if edit == "operand" and u == t:
                view = view[:-1]+str(1-int(view[-1]))
            commands[u] = tape(view), view[-1]
    clock = "".join(history)
    match(len(clock), stop+1, "all-tick clock")
    alarm = clock.find("00")+1 or None
    pending, read = "", ""
    for i in range(m):
        for j in raw_slots(m, i, fresh(m)):
            pending += occupied(landmarks[fresh(m), q.shift+j, 3])
        for u in (first(m, i), first(m, i)+510):
            triple = landmarks[u, q.shift-2, 3]
            if triple[2] == "1":
                read += triple[0]+landmarks[u+6, q.shift-2, 1]
    match(pending, next_tape(word)[1], "simultaneous pending tape")
    match(read, pending, "FIFO read")
    contact = landmarks[s, a-30, 31]
    match(contact[:30], PANEL, "Coupler panel")
    e = int(contact[30])
    match(e, int("1" in word[::2]), "generated survival bit")
    arrives = e == int(edit == "contact")
    if arrives:
        match(int(landmarks[t-117, 42, 16][::-1], 2), PACKET, "arriving packet")
    if edit == "operand" and not arrives:
        raise ValueError("restoration requires an arriving packet")
    drain = arrives and edit != "operand"
    match(alarm, stop if drain else None, "first 00 at −26")
    match(next((i for i, c in enumerate(clock) if c != RHYTHM[i % 13]), None),
          alarm, "first missed beat")
    for j in range(q.laps):
        match(commands[26*j], ("1", "1"), (j, "singleton"))
        match(commands[26*j+19][0], "11", (j, "pair"))
    tail = tuple((t+u, *commands[t+u]) for u in (0, 19, 26, 45))
    match(tail[0][2], str(int(not drain)), "physical operand at +5")
    match([w for _, w, _ in tail], ["1", "10", "0", ""] if drain else ["1", "11"]*2,
          "last two laps")
    return Result(q, engine, pending, read, e, tail, alarm, stop)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="01")
    p.add_argument("--extension", type=int, default=0)
    p.add_argument("--edit", choices=("contact", "operand"))
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    z = replay(args.word, args.extension, edit=args.edit, backend=args.backend)
    q = z.board
    print(f"{z.engine}, through {z.through}, {q.links} links, {q.laps} full laps")
    print(f"Pending {z.pending!r}, stationary reads {z.read!r}")
    print(f"Raw bit {z.generated} at site {q.contact} on tick {q.stage}")
    for u, w, b in z.commands:
        print(f"Tick {u}    queue {w!r}    site +5 reads {b}")
    print(f"First 00 ends at −26 on tick {z.first_low_pair}")


if __name__ == "__main__":
    main()
