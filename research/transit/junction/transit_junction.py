"""Short direct replay of a gate, an unbounded scan and two returning writes."""

import argparse
from dataclasses import dataclass
from functools import cache
from subprocess import run

from research.transit.instruction.transit_instruction import ROOT
from research.transit.panel.transit_panel import Command, Dates, Library, apply, compact, masks, reverse, signature

# At level 12 of an eight-tick header, two direct local catalogues suffice.
# The infinite proof uses the longer synchronized strip much farther out.
STEP = 8 << 12
EDGE = 6
WIDTH = 128


def initial(g: int) -> int:
    if not 0 <= g < 16:
        raise ValueError("expected a four-bit truth table")
    a, b, c, d = (g >> i & 1 for i in range(4))
    tag5 = not a and (c or d) and (not b or (c and d))
    tag6 = a and not b and not c and d
    return reverse(1+2*g+32*tag5+64*tag6, EDGE+1)


def update(x: int) -> int:
    return (x ^ (x << 1 | x << 2)) & ((1 << WIDTH)-1)


@cache
def address(g: int, higher: int = 0) -> int:
    """Distance measured from site +6 to the first changed ray."""
    if not 0 <= higher <= 6:
        raise ValueError("the short replay supports seven addresses")
    x = start = initial(g)
    for _ in range(STEP << higher):
        x = update(x)
    delta = x ^ start
    if not delta:
        raise RuntimeError("need a wider ray interval")
    return (delta & -delta).bit_length()-1


def local(g: int, j: int) -> Library:
    """Generate from the header alone. The alignment is tick zero here."""
    def signals():
        x = initial(g)
        for _ in range(STEP):
            yield (x >> (j-1) & 1) | (x >> (j-2) & 1) << 1
            x = update(x)

    out = Library({}, {}, {}, list(masks(signals())))
    for t, (a, b, _, d, q, _) in enumerate(out.rows[:-1]):
        if t < 11520:
            out.early[a, b, d] = t
        elif t < 25600:
            out.late[a, b, d] = t
        else:
            out.sense[q] = t
    if (len(out.early), len(out.late), len(out.sense)) != (1024, 1024, 32):
        raise RuntimeError(f"incomplete short catalogue for {g} at {j}")
    return out


def program(x: int) -> int:
    return reverse(x >> 2 & 15, 4)


def marker(x: int) -> bool:
    """Inspect the candidate header and the cells above the shared bit."""
    g = program(x)
    return x & ((1 << address(g))-1) == initial(g)


def check_markers(g: int, steps: int = 2) -> None:
    x = initial(g)
    for t in range(steps*STEP+1):
        if marker(x) != (t % STEP == 0):
            raise RuntimeError(f"unexpected instruction boundary at tick {t}")
        x = update(x)


BOTTOM = Command(1, 1, 4, 15)


@cache
def clock(g: int, lower: bool) -> tuple[Dates, ...]:
    j = address(g) if lower else address(g)-3
    lib = local(g, j)
    end = [apply(lib.rows[-1], x) & 15 for x in range(16)]
    inv = [end.index(x) for x in range(16)]
    power = list(range(16))
    cmd = BOTTOM if lower else Command(0, 0, g, 15)
    raw = read(initial(g), j)
    counter = [u ^ raw ^ 6 for u in range(8)]
    rows = []
    for n in range(32):
        incoming = counter if lower else [u ^ raw ^ state(g, n) for u in range(8)]
        data = [incoming[compact(w)] for w in power]
        answer = [cmd.step(u) for u in data]
        t = lib.early[signature(data)]
        u = lib.late[signature(answer)]
        rows.append(Dates(t, u, lib.sense[lib.rows[u][4] ^ 255]))
        power = [power[inv[w]] for w in range(16)]
        counter = [BOTTOM.step(u) for u in counter]
    if rows[:16] != rows[16:]:
        raise RuntimeError("calendar did not close")
    return tuple(rows[:16])


def event(g: int, n: int, lower: bool = False) -> Dates:
    d = clock(g, lower)[n % 16]
    t = STEP*n
    return Dates(t+d.load, t+d.write, t+d.sense)


@dataclass(frozen=True)
class Step:
    rank: int
    load: int
    release: int
    launch: int
    contact: int
    handle: int
    answer: int
    again: int
    issue: int
    reload: int

    def times(self) -> set[int]:
        return {self.load, self.release, self.launch, self.contact, self.handle,
                self.answer, self.again, self.issue, self.reload}


def plan(g: int, n: int) -> Step:
    if not 0 <= n <= 62:
        raise ValueError("short replay covers ranks 0 through 62")
    launch = STEP*(n+1)
    upper = event(g, n)
    lower = event(g, n+1, True)
    t = Step(n, upper.load, upper.write, launch, launch+(address(g)-EDGE+1)//2,
             lower.load, lower.write, event(g, n+1).load, event(g, n+1).write,
             event(g, n+2, True).load)
    if not (STEP*n < t.load < t.release < t.launch < t.contact < t.handle
            < t.answer < t.reload and t.contact < t.again < t.issue < launch+STEP):
        raise RuntimeError("wrong physical order")
    return t


def state(g: int, n: int) -> int:
    a = n >> 1 & 3
    return a | ((1-(n & 1)) ^ (g >> a & 1)) << 2


def scan_times(g: int, p: Step) -> set[int]:
    """Include both physical probe times at every distance up to the first hit."""
    k = ((p.rank+1) & -(p.rank+1)).bit_length()-1
    return set(range(p.launch, p.launch+(address(g, k)-EDGE+1)//2+1))


def sample(g: int, steps: list[Step], backend: str, edit: int | None = None) -> dict[int, int]:
    times = sorted(set().union(*(p.times() | scan_times(g, p) for p in steps)))
    if backend == "python":
        x = initial(g)
        out = {}
        t = 0
        for u in times:
            while t < u:
                if edit == t:
                    x ^= 1 << address(g)
                x = update(x)
                t += 1
            out[u] = x
        return out
    args = [ROOT / "orbit_fast", backend]
    if edit is not None:
        args.extend(("--flip", str(edit), str(WIDTH-1-address(g))))
    seed = f"{initial(g):0{WIDTH}b}"+"0"*(2*max(times))
    requests = "".join(f"{t} 0 {WIDTH}\n" for t in times)
    r = run(args, input=seed+"\n"+requests, text=True, capture_output=True, check=True)
    return dict(zip(times, (int(x, 2) for x in r.stdout.splitlines()[1:]), strict=True))


def read(x: int, j: int) -> int:
    return compact(x >> j)


def probe(rows: dict[int, int], launch: int, j: int) -> int:
    distance = j-EDGE
    bit = rows[launch+distance//2] >> j & 1
    return bit ^ (1-(distance & 1))


def verify(g: int, ranks: range, backend: str = "auto") -> dict[int, int]:
    steps = [plan(g, n) for n in ranks]
    rows = sample(g, steps, backend)
    j = address(g)
    for p in steps:
        n = p.rank
        u = state(g, n)
        d, a, b = n & 1, n >> 1 & 1, n >> 2 & 1
        out = u ^ (g >> (u & 3) & 1) << 2
        old = (1-d)+2*a+4*b
        new = d+2*(a ^ d)+4*(b ^ (d & a))
        if (read(rows[p.load], j-3), read(rows[p.release], j-3)) != (u, out):
            raise RuntimeError("gate did not compute the requested answer")
        if not marker(rows[p.launch]) or program(rows[p.launch]) != g or rows[p.launch] >> j & 1 != out >> 2:
            raise RuntimeError("launch control differs from the physical output")
        if rows[p.contact] >> j & 1 != d or rows[p.issue] >> j & 1 != d:
            raise RuntimeError("crossing was not recaptured")
        if (read(rows[p.handle], j), read(rows[p.answer], j)) != (old, new):
            raise RuntimeError("conditional lower writes failed")
        if read(rows[p.reload], j) != new or read(rows[p.again], j-3) != state(g, n+1):
            raise RuntimeError("next load did not use the captured answer")
        k = ((n+1) & -(n+1)).bit_length()-1
        stop = address(g, k)
        if any(probe(rows, p.launch, z) != int(z == stop) for z in range(EDGE+1, stop+1)):
            raise RuntimeError("unexpected first hit")
        for i in range(k+1):
            z = address(g, i)
            expected = 1-((n+1) >> i & 1)
            if rows[p.launch+(z-EDGE+1)//2] >> z & 1 != expected:
                raise RuntimeError("wrong digit written during scan")
    return rows


def intervention(g: int, n: int, backend: str = "auto") -> tuple[int, int]:
    """One diagnostic edit immediately after observing the computed answer."""
    p = plan(g, n)
    j = address(g)
    rows = sample(g, [p], backend, p.release)
    d = n & 1
    if rows[p.release] >> j & 1 != 1-d or probe(rows, p.launch, j) != d:
        raise RuntimeError("edit did not reverse scan decision")
    if rows[p.contact] >> j & 1 != 1-d or rows[p.issue] >> j & 1 != 1-d:
        raise RuntimeError("edited scan write was not reused")
    u, w = read(rows[p.handle], j), read(rows[p.answer], j)
    if u & 1 != d or w != BOTTOM.step(u) or read(rows[p.reload], j) != w:
        raise RuntimeError("second register did not follow the changed command")
    return 1-d, d


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--gate", type=int, default=8)
    parser.add_argument("--rank", type=int, default=31)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true", help="all gates and all eight input triples")
    args = parser.parse_args()
    g, n = args.gate, args.rank
    if args.all:
        for f in range(16):
            check_markers(f)
            verify(f, range(8), args.backend)
            intervention(f, f % 8, args.backend)
        print("All 128 gate and input pairs passed, plus 16 separate interventions")
    rows = verify(g, range(n, n+1), args.backend)
    p = plan(g, n)
    print(p)
    j = address(g)
    print("Shared ray", EDGE-j)
    print("First hit", EDGE-address(g, ((n+1) & -(n+1)).bit_length()-1))
    print("Ordinary and edited stop bits", intervention(g, n, args.backend))
