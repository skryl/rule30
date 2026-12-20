"""Replay a variable-date stationary alarm driven by successive live register bits."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.lamp_stop.octave import cap
from research.general.lamp_stop.octave_lookup import Contact, gate, panel, read
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow.hidden_tile_follow_tap import certificates
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse


def marker():
    q, _, _ = certificates("base")
    return f"{phase.tick(q) % (1 << 536):0536b}"[::-1]


def last(n):
    return 11550+868016*n


def layout(commands):
    if set(commands) - set("HN01"):
        raise ValueError("use H (hold), N (invert), 0 (clear), 1 (set)")
    front = "".join(a+".N.N"*91 for a in commands)
    return ".."+front+gate(1)*(2*len(commands))+gate(0)


@lru_cache(maxsize=2)
def west(n):
    """Set a checkerboard west of -519 at the latest possible miss."""
    if not PIN.is_file():
        raise ValueError("build hidden_tile_pin first")
    p = 4+26+8222*n+90*(2*n+1)+13
    clock = "".join(str(phase.pair(p+r)) for r in range(34))
    ticks = last(n)
    return _inverse("1", ticks, (clock*(ticks//34+1))[:ticks])


def install(sign, commands):
    """Use no preceding Octave slots. The wall depends on command count alone."""
    if sign not in (0, 1):
        raise ValueError("expected zero or one")
    p = 4
    data = []
    for op in layout(commands):
        data.append(read(p))
        p = (p+13) % 34
        if op != ".":
            data.append(panel(op, p))
            p = (p+19) % 34
    data.append(read(p))
    n = len(commands)
    body = "".join(data)[::-1]
    if len(body) != 773+285889*n+3094+519+last(n):
        raise AssertionError("wrong receiver boundary")
    patch = west(n)+body+f"{cap(1-sign):0305b}"[::-1]
    return Row(patch, -520-4*last(n), "01")


def schedule(sign, commands, flip=None):
    if flip is not None and not 0 <= flip < len(commands):
        raise ValueError("flip selects a command, numbered from zero")
    t = 2290
    i = 285889*len(commands)+3094
    total = 0
    for k, a in enumerate(commands):
        sign = {"H": sign, "N": 1-sign, "0": 0, "1": 1}[a]
        t += 3742
        i -= 1241
        yield Contact(t, i, sign)
        if k == flip:
            sign ^= 1
        total += sign
        t += 91*(9294-68*sign)
        i -= 3094*(90+2*sign)
    t += 9260*(2*(len(commands)-total)+1)
    if t != last(len(commands))-24708*total:
        raise AssertionError("incorrect traversal time")
    yield Contact(t, 0, int(total > 0))


@dataclass(frozen=True)
class Observation:
    engine: str
    contacts: tuple[Contact, ...]
    first_hit: int | None
    cap: tuple[str, ...]


def replay(sign, commands, *, flip=None, scan=False, backend="auto"):
    if backend == "auto" and not EXE.is_file():
        raise ValueError("build orbit_fast first")
    points = tuple(schedule(sign, commands, flip))
    row = install(sign, commands)
    edit = (points[flip].tick, points[flip].site) if flip is not None else None
    t, hit = points[-1].tick, points[-1].bit
    requests = [(p.tick, p.site, 17) for p in points[:-1]]
    requests.extend([(t, -519, 536), (t+1, -519, 2), (t+2, -519, 2)])
    engine, readings = sample(row, requests, backend, flip=edit)
    if readings[:-3] != [MARKS[p.bit] for p in points[:-1]]:
        raise AssertionError(("commands", points, readings[:-3]))
    if readings[-3][-17:] != MARKS[hit] or (readings[-3] == marker()) != bool(hit):
        raise AssertionError("incorrect detector word")
    if scan:
        # The full detector ends in MARKS[1]. Every earlier tick must miss this suffix.
        _, first_tick = first(row, MARKS[1], t, engine, site=0, flip=edit)
        if first_tick != (t if hit else None):
            raise AssertionError(("early report", t, first_tick))
    guard = ()
    if not hit:
        guard = (readings[-3][:2], readings[-2], readings[-1])
        if guard != ("00", "10", "01"):
            raise AssertionError(("checkerboard", guard))
    return Observation(engine, points, t if hit else None, guard)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sign", type=int, choices=(0, 1))
    parser.add_argument("commands", help="H, N, 0 or 1 for every command")
    parser.add_argument("--flip", type=int, help="reverse one generated command result")
    parser.add_argument("--scan", action="store_true", help="also scan every earlier tick")
    args = parser.parse_args()
    print(replay(args.sign, args.commands, flip=args.flip, scan=args.scan))
