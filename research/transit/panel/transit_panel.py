"""Clock calibration and independent replays for two overlapping registers."""

import argparse
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from functools import cache
from subprocess import run

from research.transit.instruction.transit_instruction import ROOT, wall
from research.transit.west.transit_west import bits, check

WIDTH = 44064
CUT = 9504
FINISH = 21600
TICKS = 22016

# Short numerical example. Distances count leftward from a single one.
UPPER = 36
SHARED = 39
LEFT = 43
PERIOD = 32768
Masks = tuple[int, int, int, int, int, int]
Signature = tuple[int, int, int]


@cache
def strip() -> tuple[int, ...]:
    """Rebuild every new column from the shorter synchronized cycle."""
    cols = [sum((x >> j & 1) << t for t, x in enumerate(wall())) for j in range(6144)]
    for _ in range(6144, WIDTH):
        a, b = cols[-2:]
        if not b:
            raise RuntimeError("unforced column")
        c = 0
        for _ in range(16):
            q = a ^ (b | c)
            c = ((q << 1) & 65535) | (q >> 15)
        cols.append(c)
    initial = sum((c & 1) << i for i, c in enumerate(cols))
    if f"0x{initial:x}\n" not in (ROOT / "Rule30/TransitPanelWall.lean").read_text():
        raise RuntimeError("extended row differs from Lean")
    rows = []
    x = initial
    for _ in range(16):
        rows.append(x)
        x = (x << 2 ^ (x << 1 | x)) & ((1 << WIDTH)-1)
    if x != initial:
        raise RuntimeError("cycle did not close")
    return tuple(rows)


def crossing(r: int) -> Iterable[int]:
    """The two physical controls, adjacent one first."""
    rows = strip()
    for t in range(TICKS):
        yield (rows[t % 16] >> (r+2*t+1)) & 3


def masks(controls: Iterable[int]) -> Iterable[Masks]:
    """Run eight ABC assignments with D=E=0. Track the effect of D=1."""
    a, b, c, d, q, e = 0xAA, 0xCC, 0xF0, 0, 0, 0
    yield a, b, c, d, q, e
    for code in controls:
        a, b, c, d, q, e = (
            a ^ (255 if code else 0), b ^ (a | (255 if code & 1 else 0)),
            c ^ (a | b), d ^ (b | c), q ^ (c ^ 255), e ^ (c | d),
        )
        yield a, b, c, d, q, e


def apply(row: Masks, value: int) -> int:
    """Five sites ABCDE, A in bit zero."""
    a, b, c, d, q, e = row
    i = value & 7
    if value & 8:
        e ^= q
    raw = sum(((w >> i) & 1) << j for j, w in enumerate((a, b, c, d, e)))
    return raw ^ (value & 24)


@dataclass
class Library:
    early: dict[Signature, int]
    late: dict[Signature, int]
    sense: dict[int, int]
    rows: list[Masks]


def catalog(controls: Iterable[int]) -> Library:
    out = Library({}, {}, {}, list(masks(controls)))
    for t, (a, b, _, d, q, _) in enumerate(out.rows[:TICKS]):
        if a not in (0xAA, 0x55) or b not in (0xCC, 0x99, 0x66, 0x33):
            raise RuntimeError("nontriangular operands")
        if (d >> 4 ^ (d & 15)).bit_count() % 2 or q >> 4 ^ (q & 15) not in (0, 15):
            raise RuntimeError("unexpected dependence on the spacer")
        if t < CUT:
            out.early[a, b, d] = t
        elif t < FINISH:
            out.late[a, b, d] = t
        else:
            out.sense[q] = t
    if (len(out.early), len(out.late), len(out.sense)) != (1024, 1024, 32):
        raise RuntimeError("incomplete library")
    return out


def reverse(v: int, width: int) -> int:
    return int(bits(v, width), 2)


def replay_crossing(r: int, lib: Library, backend: str) -> str:
    """Compare every chosen date on each of the sixteen initial ABCD values."""
    control = strip()[0] >> (r+1)
    dates = sorted([*lib.early.values(), *lib.late.values(), *lib.sense.values()])
    for x in range(16):
        seed = bits((control << 5) | (reverse(x, 4) << 1), 5+2*TICKS)
        queries = [(t, 0, 5, reverse(apply(lib.rows[t], x), 5)) for t in dates]
        name = check(seed, queries, backend)
    return name


@dataclass(frozen=True)
class Command:
    a: int
    b: int
    d: int
    probe: int

    def step(self, u: int) -> int:
        """Three observed bits, packed as A+2B+4D."""
        return u ^ self.a ^ ((self.b >> (u & 1) & 1) << 1) ^ ((self.d >> (u & 3) & 1) << 2)


def compact(x: int) -> int:
    """Remove C."""
    return (x & 3) | ((x & 8) >> 1)


def signature(values: Sequence[int]) -> Signature:
    return tuple(sum((u >> k & 1) << i for i, u in enumerate(values[:8])) for k in range(3))


@dataclass(frozen=True)
class Dates:
    load: int
    write: int
    sense: int


def schedule(lib: Library, script: Sequence[Command], count: int) -> list[Dates]:
    """Cancel each visit's native return map before selecting both dates."""
    end = [apply(lib.rows[-1], x) & 15 for x in range(16)]
    inv = [end.index(x) for x in range(16)]
    entry = [compact(x) for x in range(16)]
    dates = []
    for n in range(count):
        cmd = script[n % len(script)]
        out = [cmd.step(u) for u in entry]
        a = lib.early[signature(entry)]
        b = lib.late[signature(out)]
        live = sum((cmd.probe >> (u & 3) & 1) << i for i, u in enumerate(entry[:8]))
        c = lib.sense[lib.rows[b][4] ^ live]
        dates.append(Dates(a, b, c))
        entry = [out[inv[x]] for x in range(16)]
    return dates


@cache
def short(j: int) -> Library:
    """A separate direct calculation for a short single-cell example."""
    x = 1
    controls = []
    for _ in range(PERIOD):
        controls.append(((x >> (j-1)) & 1) | (((x >> (j-2)) & 1) << 1))
        x = (x ^ ((x << 1) | (x << 2))) & ((1 << (LEFT+1))-1)
    if (x ^ 1) & ((1 << (SHARED+1))-1) != 1 << SHARED:
        raise RuntimeError("wrong rightmost change")
    return catalog(controls)


UP = (Command(1, 2, 6, 2),)
# The shared bit is toggled by A XOR B at each upper visit.
DOWN = tuple(Command(a, 2, 8, 6) for a in (0, 1, 1, 0))


@cache
def dates(j: int) -> tuple[Dates, ...]:
    program = UP if j == UPPER else DOWN
    seq = schedule(short(j), program, 32)
    if seq[16:] != seq[:16]:
        raise RuntimeError("clock did not close")
    return tuple(seq[:16])


def observation(j: int, n: int) -> Dates:
    d = dates(j)[n % 16]
    t = PERIOD*n
    return Dates(t+d.load, t+d.write, t+d.sense)


def native(data: int, times: Sequence[int], backend: str, edit: int | None = None) -> dict[int, int]:
    """Start with D,E,F,G at distances 39..42 and a single one at 0."""
    if not 0 <= data < 16:
        raise ValueError("expected four bits")
    args = [ROOT / "orbit_fast", backend]
    if edit is not None:
        args.extend(("--flip", str(edit), str(LEFT-SHARED)))
    seed = bits(reverse(1 | data << SHARED, LEFT+1), 2*max(times)+LEFT+1)
    cases = "".join(f"{t} 0 {LEFT-UPPER+1}\n" for t in times)
    out = run(args, input=seed+"\n"+cases, check=True, capture_output=True, text=True)
    return dict(zip(times, (int(row, 2) for row in out.stdout.splitlines()[1:]), strict=True))


def replay(data: int, backend: str, edit: int | None = None) -> dict[int, int]:
    times = set()
    for j in (UPPER, SHARED):
        for n in range(17):
            d = observation(j, n)
            times.update((d.load, d.write, d.sense))
    return native(data, sorted(times), backend, edit)


def verify_pair(backend: str = "auto") -> list[dict[int, int]]:
    """Every lower initialization. Compare the ordinary cell values at all dates."""
    rows = [replay(v, backend) for v in range(16)]
    for v, samples in enumerate(rows):
        seen = set()
        for n in range(16):
            for j, script in ((UPPER, UP), (SHARED, DOWN)):
                cmd = script[n % len(script)]
                d = observation(j, n)
                u = compact(samples[d.load] >> (j-UPPER))
                w = compact(samples[d.write] >> (j-UPPER))
                y = compact(samples[observation(j, n+1).load] >> (j-UPPER))
                if (w, y) != (cmd.step(u), w):
                    raise RuntimeError("instruction or return mismatch")
                flip = rows[v ^ (1 << (j-UPPER))]
                diff = samples[d.sense] ^ flip[d.sense] ^ samples[d.write] ^ flip[d.write]
                if (diff >> (j-UPPER+4) & 1) != (cmd.probe >> (u & 3) & 1):
                    raise RuntimeError("receiver did not respond to D as requested")
            sent = observation(UPPER, n).write
            used = observation(SHARED, n+1).load
            if sent >= used or (samples[sent] ^ samples[used]) & 8:
                raise RuntimeError("overlapping receivers disagree on D")
            seen.add(compact(samples[used] >> 3))
        if len(seen) != 8:
            raise RuntimeError("missing lower assignment")
    return rows


def intervention(n: int, data: int, backend: str = "auto") -> tuple[int, int]:
    """Change just the higher answer. The next lower command reads that change."""
    t = observation(UPPER, n).write
    d = observation(SHARED, n+1)
    times = [t, d.load, d.write, observation(SHARED, n+2).load]
    answers = []
    for edit in (None, t):
        rows = native(data, times, backend, edit)
        u = compact(rows[d.load] >> 3)
        w = compact(rows[d.write] >> 3)
        if w != DOWN[(n+1) % 4].step(u) or compact(rows[times[-1]] >> 3) != w:
            raise RuntimeError("lower operation failed after edit")
        answers.append(u & 1)
    if answers[0] == answers[1]:
        raise RuntimeError("higher result failed to reach the lower command")
    return answers[0], answers[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--all", action="store_true", help="native replay of all 32 long-strip alignments")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    rows = verify_pair(args.backend)[0]
    print("Visit  Write D   Read D   Write G  DEG before/after")
    for n in range(16):
        t = observation(UPPER, n).write
        q = observation(SHARED, n+1)
        x = compact(rows[q.load] >> 3)
        y = compact(rows[q.write] >> 3)
        print(f"{n:5d} {t:8d} {q.load:8d} {q.write:8d}  {bits(x, 3)} / {bits(y, 3)}")
    print("D at second handoff, ordinary and diagnostic", intervention(1, 0, args.backend))
    if args.all:
        for r in range(32):
            name = replay_crossing(r, catalog(crossing(r)), args.backend)
        print(f"Checked all 32 alignments and 16 initial assignments using {name}")
