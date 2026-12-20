"""A destructive zero test driving new arithmetic and a stationary alarm.

Commands + - . update the counter. ? and ! replace it by its positive
or zero predicate and set the marker to the old positive predicate.
1 and 0 add one when the marker matches, leaving it available for reuse.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_guard as guard
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler, MINUS, PLUS, PULSE
from research.general.grid_revisit import grid_revisit_clock_rail as rail
from research.general.grid_revisit.grid_revisit_clock_rail_counter import cap
from research.general.orbits.orbits import EXE, ports, sample
from research.general.rule30.rule30 import Row

FORK = 0xC8
KEEP = 0x6DEDE
STEPS = {"+": (1816, 1275), ".": (1816, 1275), "-": (1816, 1275),
         "?": (724, 495), "!": (724, 495), "1": (713, 495), "0": (713, 495)}


@dataclass(frozen=True)
class Layout:
    n: int
    d: int
    buffer: int
    c: int
    k: int
    s: int
    r: int


def layout(program, e=19, extra=0):
    if set(program)-STEPS.keys() or min(e, extra) < 0:
        raise ValueError("expected +-.?!10 commands and nonnegative spacing")
    d = 4+sum(STEPS[x][1] for x in program)
    b = (d+119)//120
    n = 33+sum(STEPS[x][0] for x in program)+713*b
    c = 33*b+e
    k = c+36+extra
    return Layout(n, d, b, c, k, n+218*k-15*c-d-1, d+15*c+495*k-232)


@lru_cache(maxsize=8)
def compile_tape(program):
    """Compile the same word for both input bits, without simulating a test."""
    g = layout(program)
    cpu = _Compiler()
    cpu.append(KEEP, 19, PULSE[:4])
    for x in program:
        if x in guard.CODES:
            for j, b in enumerate(guard.CODES[x]):
                cpu.append(guard.GUARDS[int(b)], 195, PULSE*9)
                cpu.append(MINUS, 713, PULSE*(33+j))
        else:
            if x in "?!":
                cpu.append(FORK, 11, "")
            cpu.append(PLUS if x in "!0" else MINUS, 713, PULSE*33)
    cpu.append(FORK, 11, "")
    for _ in range(g.buffer):
        cpu.append(MINUS, 713, "")
    if cpu.width+3 != g.n or cpu.depth != g.d:
        raise AssertionError("unexpected script dimensions")
    return f"{cpu.word:0{cpu.width}b}"


def install(program, a, e=19, extra=0):
    """One input site, fixed checkerboard and blank exteriors."""
    if a not in (0, 1):
        raise ValueError("expected one bit")
    g = layout(program, e, extra)
    gap = (f"{rail.phases()[11]:0713b}"*g.k)[1:]
    data = cap(g.r)+gap+compile_tape(program)+f"{int(a)}00"
    row = Row(data, -1160-4*g.r, "01", "0")
    if row.start+len(row.data) != g.s+1:
        raise AssertionError("misaligned receiver")
    return g, row


def controls(program, s):
    """Literal nonzero cells at every test including the last fork."""
    t, n = 4, 22
    for x in program:
        if x in "?!":
            yield t+1, s+t-n
        width, ticks = STEPS[x]
        t, n = t+ticks, n+width
    yield t+1, s+t-n


@dataclass(frozen=True)
class Result:
    engine: str
    controls: str
    first: tuple[int, int] | None


def replay(program, a, *, e=19, backend="auto", flip=None):
    """Read actual control cells and continuously search all 218 fixed ports."""
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    g, row = install(program, a, e)
    pins = list(controls(program, g.s))
    if flip is not None and flip not in range(len(pins)):
        raise ValueError("expected a test index inside the script")
    edit = pins[flip] if flip is not None else None
    _, values = sample(row, [(*p, 1) for p in pins], backend, flip=edit)
    engine, hit = ports(row, rail.MARKER, g.r+232, 218, backend, site=-773, flip=edit)
    return Result(engine, "".join(values), hit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", help="counter program over + - . ? ! 1 0")
    parser.add_argument("a", type=int, choices=(0, 1))
    parser.add_argument("--flip", type=int, help="toggle a computed nonzero bit after observing it")
    args = parser.parse_args()
    print(replay(args.program, args.a, flip=args.flip))
