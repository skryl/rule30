"""A literal-addressed signed counter feeding an intrinsic Rule 30 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_delay_latch_select as select
from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.lamp_stop.octave_lookup import panel, read
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow.hidden_tile_follow_tap import certificates
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse


def marker():
    q, _, _ = certificates("high")
    return f"{phase.tick(q) % (1 << 536):0536b}"[::-1]


def capacity(n):
    return max(0, 2*n-1)


def origin(n):
    return 3734+282761*n


def date(B, n):
    return 1242+3060*B+837142*n+3742+8880*(B+n+1)


def terms(script):
    for c in script:
        if c not in "HN01hn+-":
            raise ValueError("use H, N, 0, 1 for ordinary jobs and h, n, -, + to skip charging")
        yield {"+": "1", "-": "0"}.get(c, c.upper()), c in "HN01"


def layout(B, script):
    assignments = (a+(".N.N" if used else ".H.H")*90 for a, used in terms(script))
    return "".join(assignments)+"0"+"."*(10*(B+len(script)))+".0.1"


@lru_cache(maxsize=2)
def cap(B, n):
    """The entire western guard is independent of requests, payloads and commands."""
    if not PIN.is_file():
        raise ValueError("build hidden_tile_pin first")
    p = 24+8132*n+32+130*(B+n)+90+13
    clock = "".join(str(phase.pair(p+r)) for r in range(34))
    t = date(B, n)+414
    return _inverse("1", t, (clock*(t//34+1))[:t])


def install(q, w, script):
    """Build all regions without selecting a request or computing any register value."""
    source = select.source(q, w)
    B, n = capacity(len(q)), len(script)
    p = 24
    data = []
    for op in layout(B, script):
        data.append(read(p))
        p = (p+13) % 34
        if op != ".":
            data.append(panel(op, p))
            p = (p+19) % 34
    data.append(read(p))
    body = "".join(data)[::-1]
    t = date(B, n)+414
    if len(body) != origin(n)+519+t:
        raise AssertionError("incorrect receiver boundary")
    return Row(cap(B, n)+body+source, -520-4*t, "01", select.east())


@dataclass(frozen=True)
class Phase:
    tick: int
    site: int
    sign: int
    count: int


def schedule(q, w, script, flip=None):
    if len(binary(q)) != len(binary(w)):
        raise ValueError("exactly one payload bit per request cell")
    if flip is not None and ("1" not in q or not 0 <= flip < len(script)):
        raise ValueError("choose a generated bit of an active command, numbered from zero")
    if "1" not in q:
        return
    B = capacity(len(q))
    k = q.index("1")
    count = 2*(len(q)-1-k)+int(w[k])
    sign = 1
    t = 1242+3060*(B-count)
    i = origin(len(script))-675+t
    yield Phase(t, i, sign, count)
    for idx, (op, active) in enumerate(terms(script)):
        sign = {"H": sign, "N": 1-sign, "0": 0, "1": 1}[op]
        t += 3742
        i -= 1241
        yield Phase(t, i, sign, count)
        if idx == flip:
            sign ^= 1
        delta = (2*sign-1)*active
        count += delta
        t += 833400-3060*delta
        i -= 278460+3060*delta
        yield Phase(t, i, sign, count)


@dataclass(frozen=True)
class Observation:
    engine: str
    phases: tuple[Phase, ...]
    first_hit: int | None
    guard: str | None


def replay(q, w, script, *, flip=None, scan=False, backend="auto"):
    if backend == "auto" and not EXE.is_file():
        raise ValueError("build orbit_fast first")
    row = install(q, w, script)
    phases = tuple(schedule(q, w, script, flip))
    edit = phases[2*flip+1] if flip is not None else None
    pin = None if edit is None else (edit.tick, edit.site)
    n, B = len(script), capacity(len(q))
    value = phases[-1].count if phases else None
    hit = value is not None and value > 0
    t = date(B, n)-11940*value if hit else date(B, n)+414
    windows = [(p.tick, p.site, 17) for p in phases]
    windows.extend([(t, -519, 536), (t+9, -519, 2)])
    engine, values = sample(row, windows, backend, flip=pin)
    if values[:-2] != [MARKS[p.sign] for p in phases]:
        raise AssertionError(("command contacts", phases, values[:-2]))
    if (values[-2] == marker()) != hit or (not hit and values[-1] != "01"):
        raise AssertionError(("receiver", t, hit, values[-2:]))
    if scan:
        _, first_tick = first(row, MARKS[0], t if hit else t+8, engine, site=0, flip=pin)
        if first_tick != (t if hit else None):
            raise AssertionError(("earlier low mark", t, first_tick))
    return Observation(engine, phases, t if hit else None, None if hit else values[-1])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", help="request bits, first consulted first")
    parser.add_argument("w", help="literal payload bits")
    parser.add_argument("script", help="H, N, 0, 1 to update and charge, h, n, -, + to update only")
    parser.add_argument("--flip", type=int, help="flip a generated bit before its charge")
    parser.add_argument("--scan", action="store_true", help="check the low 17-cell suffix every tick")
    args = parser.parse_args()
    print(replay(args.q, args.w, args.script, flip=args.flip, scan=args.scan))
