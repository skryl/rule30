"""Drive a stationary half-adder while the residual unary count travels east."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch as epoch
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.lamp_stop import borrow_toggle as toggle
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse

SEED = (0xc1eca7b8c, 0xc1eca9f5d)
EDGE = (0x196cccccc, 0x1958d8339)


def _back(data, ticks, clock, closed):
    if closed:
        tone = "".join(map(str, clock))
        return _inverse("1"+data, ticks, (tone*(ticks//len(tone)+1))[:ticks])[1:]
    return route._rewind(route._clock(clock, ticks), data)


@lru_cache(maxsize=12)
def western(n, d, ops, closed):
    """The arithmetic and its bridge depend only on dimensions and program."""
    if d not in (0, 1):
        raise ValueError("polarity must be a bit")
    if closed and not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin for the closed installation")
    data = toggle.stock(binary(ops), closed=closed)
    for code, word in reversed(toggle.DECK[1][2:]):
        data = _back(data+toggle._bits(word), 24, tuple(map(int, toggle._clock(code))), closed)
    edge = [EDGE[d] >> (2*i) & 3 for i in range(17)]
    data = _back(data, 17, edge, closed)+f"{SEED[d]:036b}"[::-1]
    clock = epoch.table.receiver()[1]
    tick = epoch.start(n)
    return _back(data, tick, [clock[(25-tick+i) % 68] for i in range(68)], closed)


def install(a, b, c, r, d, ops, *, closed=False):
    """Set d=0 to add to [K=0], or d=1 to add to [K>0]."""
    if r < 0:
        raise ValueError("negative address")
    n = len(a)
    q = "0"*(4*r)+"1"
    commands = epoch.distance.program(a, b, c)
    core = epoch.xor.install(q, q, commands)
    front = epoch.table.connect(core, 24+85*len(commands), epoch.distance.nominal(n)+2438, 0)
    data = western(n, d, ops, closed)
    left = -4-epoch.start(n)-len(data)
    if closed and left != -23-96*(4*len(ops)+2)-68-4*epoch.start(n):
        raise AssertionError("wrong checkerboard cutoff")
    return Row(data+cone(front, front.start+32, epoch.wall(n, r)), left,
               left="10" if closed else "0")


@dataclass(frozen=True)
class Trace:
    engine: str
    first: int
    live: int
    register: str
    operands: str
    carries: str
    reports: tuple[int, ...]
    countdown: str
    payload: int


def replay(a, b, c, ops, *, r=0, d=1, flip=False, closed=False, extra=0, backend="auto"):
    """Check every post-launch tick through the requested operations.

    The diagnostic flip changes the one pin at D+15. The countdown stays
    on the original ray. With closed=True, extra ticks check final silence.
    """
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying this installation")
    if extra < 0 or (extra and not closed):
        raise ValueError("extra ticks need the closed installation")
    row = install(a, b, c, r, d, ops, closed=closed)
    tick = epoch.start(len(a))
    begin = tick+65
    end = begin+96*len(ops)
    live = (tick+15, -10, 1)
    readings = [(t, toggle.REGISTER, 7) for t in range(tick+17, end+extra+1)]
    commands = [(t, toggle.OPERAND, 1) for t in range(begin, end, 96)]
    carries = [(t, toggle.CARRY, 1) for t in range(begin+96, end+1, 96)]
    k = 135*r+sum(x != y for x, y in zip(a, b, strict=True))
    remaining = [(tick+272*m, -3+272*m, 1) for m in range(k+1)]
    payload = (tick+272*k+14, 11+272*k, 1)
    windows = sorted([live, payload]+readings+commands+carries+remaining)
    engine, values = sample(row, windows, backend, flip=live[:2] if flip else None)
    seen = dict(zip(windows, values, strict=True))
    states = "".join(seen[t, toggle.REGISTER, 7][0] for t in range(begin, end+1, 96))
    reports = tuple(q[0] for q in readings if seen[q] == toggle.WORD)
    return Trace(engine, begin, int(seen[live]), states, "".join(map(seen.get, commands)),
                 "".join(map(seen.get, carries)), reports, "".join(map(seen.get, remaining)),
                 int(seen[payload]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("c", type=int, choices=(0, 1))
    parser.add_argument("ops", help="bits to add in order")
    parser.add_argument("--r", type=int, default=0)
    parser.add_argument("--zero", action="store_true", help="start from [K=0]")
    parser.add_argument("--flip", action="store_true", help="diagnostic edit to the live pin")
    parser.add_argument("--closed", action="store_true", help="include the final checkerboard")
    parser.add_argument("--extra", type=int, default=0, help="extra ticks with --closed")
    args = parser.parse_args()
    print(replay(args.a, args.b, args.c, args.ops, r=args.r, d=int(not args.zero),
                 flip=args.flip, closed=args.closed, extra=args.extra))
