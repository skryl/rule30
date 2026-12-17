"""A phase choice changes both the FIFO source and the date of the Meter release."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.coupler.overview.coupler import STOCK, WALL, successors
from research.cyclic.scan.cyclic_scan import HEADER, PACKETS, WORDS, labels, match
from research.cyclic.scan_canal.cyclic_scan_canal import LEFT, Layout, layout
from research.hidden_tile.register.hidden_tile_register import DRIVE
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET
from research.watch_head_canal.meter.watch_head_canal_meter import RHYTHM, tape

PROGRAM = Program(("0", "10"))
FAST = STOCK ^ (1 << 13)
WRITE = 248


def parts(word, prefix):
    if len(binary(word)) % 2 != 1 or "1" in word[2::2]:
        raise ValueError("expected B followed by any number of pairs a0")
    return int(word[0]), ("0"+word[0] if prefix else "")+word[1:]


def panel(b):
    return f"{FAST if b else STOCK:030b}"[::-1]


@lru_cache(maxsize=8)
def western(board, b):
    """Just the first letter and the geometry enter the panel preparation."""
    width = board.cut-42
    count = width-29
    target = (WALL*(1+count//533))[:count][::-1]+panel(b)[:29]
    return _inverse(target, board.stage, DRIVE)[-width:]


def seed(word, extension=0, *, prefix=False):
    b, data = parts(word, prefix)
    board = layout(len(data)//2, extension)
    stock = WORDS[0][-1:]+WORDS[0]*6
    packets = "".join(PACKETS[int(v)] for v in labels(data)[::-1])
    return Row(western(board, b)+stock+packets+HEADER, 42, LEFT, WORDS[0])


def slots(m, prefix):
    """Stationary read dates and capacities for all slots, occupied or empty."""
    if prefix:
        yield 221*m+1421, 1
    for i in range(int(prefix), m):
        yield 221*m+14076*i+367, 2


def source(word):
    """Run the actual tag program until a repeat or a halt."""
    parts(word, False)
    seen = set()
    pending = None
    for t, state in enumerate(PROGRAM.states(word, 3*len(word)+1)):
        phase, w = state
        if t < len(word):
            continue
        if t == len(word):
            match(phase, 1, "first pass phase")
            pending = w
        if not w or state in seen:
            return pending, not w
        seen.add(state)
    raise AssertionError("expected a first-pass repeat or complete erasure")


@dataclass(frozen=True)
class Result:
    board: Layout
    engine: str
    pending: str
    read: str
    phase: int
    data: int
    commands: tuple
    first_low_pair: int | None
    through: int


def replay(word, extension=0, *, prefix=False, edit=None, backend="auto"):
    """Use one Rule 30 replay, from tick 0 through the later possible report.

    The sample sites depend only on length and layout. Diagnostic interventions
    occur just after sampling the raw two inputs to the gate.
    """
    b, data = parts(word, prefix)
    m = len(data)//2
    q = layout(m, extension)
    s, a, t = q.stage, q.contact, q.release
    flips = {None: [], "phase": [(s, a-17)], "data": [(s, a)]}
    if edit not in flips:
        raise ValueError("unknown diagnostic edit")
    stop, head = t+73, q.shift-2
    checks = [(s, a-30, 31), (t-117, 42, 16), (t-143, 42, 16)]
    for u, k in slots(m, prefix):
        j = head-u+WRITE
        checks += [(0, j, 3), (WRITE, j, 3), (u, head, 3)]
        if k == 2:
            checks.append((u+6, head, 1))
    requests = sorted(checks+[(u, -26, 32 if u % 26 in (0, 19) else 1)
                              for u in range(stop+1)])
    engine, views = sample(seed(word, extension, prefix=prefix), requests, backend,
                           flips=flips[edit])

    landmarks, commands = {}, {}
    history = []
    for key, view in zip(requests, views):
        u, i, width = key
        if i != -26:
            landmarks[key] = view
            continue
        history.append(view[0])
        if width == 32:
            commands[u] = tape(view), view[-1]
    clock = "".join(history)
    match(len(clock), stop+1, "all-tick clock")
    alarm = clock.find("00")+1 or None
    pending, read = "", ""
    for u, k in slots(m, prefix):
        j = head-u+WRITE
        match(landmarks[0, j, 3], "100" if k == 1 else "000", "old cells")
        triple = landmarks[WRITE, j, 3]
        match(landmarks[u, head, 3], triple, "stationary slot")
        if triple[2] == "1":
            pending += triple[:k]
            read += triple[0]+(landmarks[u+6, head, 1] if k == 2 else "")
        else:
            match(triple, "000", "vacant slot")
    queued, stops = source(word)
    match(pending, queued if prefix else queued[b:], "generated letters")
    match(read, pending, "stationary FIFO read")

    raw = landmarks[s, a-30, 31]
    match(raw[:30], panel(b), "control panel")
    phase, eastern = int(raw[13]), int(raw[30])
    match(eastern, int("1" in word[1::2]), "scan output")
    control = phase ^ (edit == "phase")
    arrives = bool(control or not (eastern ^ (edit == "data")))
    if edit == "phase":
        stops = source(str(1-b)+word[1:])[1]
    if edit != "data":
        match(arrives, stops, "tag-program halt")
    trigger = t-26*control
    if arrives:
        match(int(landmarks[trigger-117, 42, 16][::-1], 2), PACKET, "arriving packet")
    match(alarm, trigger+73 if arrives else None, "first 00 at −26")
    match(next((i for i, c in enumerate(clock) if c != RHYTHM[i % 13]), None),
          alarm, "first missed beat")
    for j in range(trigger//26):
        match(commands[26*j], ("1", "1"), (j, "singleton"))
        match(commands[26*j+19][0], "11", (j, "pair"))
    tail = tuple((trigger+u, *commands[trigger+u]) for u in (0, 19, 26, 45))
    match(tail[0][2], str(int(not arrives)), "physical operand at +5")
    match([w for _, w, _ in tail], ["1", "10", "0", ""] if arrives else ["1", "11"]*2,
          "last two laps")
    return Result(q, engine, pending, read, phase, eastern, tail, alarm, stop)


def stages():
    """All possible eastern continuations of the fast contact, one step at a time."""
    low = sum((COLUMNS[40-i] >> 4 & 1) << i for i in range(41))
    width, possible = 71, {low | FAST << 41}
    for t in range(176):
        fixed = width-6
        base = min(possible) % (1 << fixed)
        if any(x % (1 << fixed) != base for x in possible):
            raise AssertionError("prefix disagreement")
        yield fixed, base, sorted(x >> fixed for x in possible)
        c = CLOCK >> ((5+t) % 13) & 1
        if t == 175:
            if width < 16 or any(x % 65536 != PACKET for x in possible):
                raise AssertionError("terminal packet")
            return
        if not c and base & 1:
            raise AssertionError("premature hit")
        image = successors(possible, width, (5+t) % 13)
        v, changed = min(image), 0
        for x in image:
            changed |= v ^ x
        if changed:
            width = min(width, (changed & -changed).bit_length()-1+6)
        possible = {x % (1 << width) for x in image}


def lean():
    def line(stage):
        k, x, values = stage
        return f"⟨{k},{x:#x},[{','.join(map(str, values))}]⟩"

    first, *rest = stages()
    print("""import Rule30.WatchHeadCanalRun

/-! Generated by cyclic_scan_choice.py --lean. A single change to
the panel sends a packet one lap early, independently of all sites
above the panel, including the scan result. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

def initial : Stage := """+line(first))
    print("def path : List Stage :=\n  ["+",\n   ".join(map(line, rest))+"]")
    print("""
set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
theorem checked : check 5 initial path=true := by decide +kernel

end Rule30.CyclicScan.Choice""")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="110")
    p.add_argument("--extension", type=int, default=0)
    p.add_argument("--prefix", action="store_true", help="also materialize the leading zero")
    p.add_argument("--edit", choices=("phase", "data"))
    p.add_argument("--backend", default="auto")
    p.add_argument("--lean", action="store_true", help="print the 175-tick certificate")
    args = p.parse_args()
    if args.lean:
        return lean()
    z = replay(args.word, args.extension, prefix=args.prefix, edit=args.edit,
               backend=args.backend)
    q = z.board
    print(f"{z.engine}, through {z.through}, {q.links} links")
    kind = "tape" if args.prefix else "blocks"
    print(f"Pending {kind} {z.pending!r}, stationary reads {z.read!r}")
    print(f"Tick {q.stage}    site {q.contact-17} reads {z.phase}    "
          f"site {q.contact} reads {z.data}")
    for u, w, b in z.commands:
        print(f"Tick {u}    queue {w!r}    site +5 reads {b}")
    print(f"First 00 ends at −26 on tick {z.first_low_pair}")


if __name__ == "__main__":
    main()
