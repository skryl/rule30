"""A matched Quiet chamber, one actual head and two physical directions."""
from dataclasses import dataclass

from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import Plan, schedule, _date, _pair
from research.general.orbits.orbits import EXE, sample
from research.quick_library.steer.quick_library_steer import bits, strip, WEST_TAIL
from research.general.rule30.rule30 import Row
from research.watch_head_canal.solo.watch_head_canal_solo import PAD, geometry
from research.watch_head_canal.welcome.watch_head_canal_welcome import PLATE, detect


def wait(gap):
    if gap < 6:
        raise ValueError("need at least six sites to the pair")
    if gap < 22:
        return (12, 4, 7, 9, 12, 6, 11, 23, 12, 8, 11, 13, 15, 10, 15, 22)[gap-6]
    return 4*(gap//8)+(3, 5, 7, 2, 7, 11, 8, 4)[gap % 8]


def marker(gap, high):
    if gap < 6:
        raise ValueError("need at least six sites to the pair")
    entry = 4 if gap == 6 or gap % 8 == 4 or (gap % 8 == 5 and gap != 13) else 8
    return bits(entry+int(not high), 4)


def guard(width):
    """West word on the actual head row. Fixed high shields the unknown head."""
    if width < 33:
        raise ValueError("the target must span the entire Solo register")
    target = strip(-width-116, width-32)+bits(PAD, 32)
    a, b = 1, 0
    cells = [a]
    for c in reversed(target[1:]):
        a, b = int(c) ^ (a | b), a
        cells.append(a)
    return "".join(map(str, reversed(cells)))


def lower(z, t):
    """Pin two columns at times 0 through t-1, then invert to the west."""
    a = b = 0
    for s in range(t):
        a |= (z & 1) << s
        b |= (z & 2) << s >> 1
        z ^= (z >> 1) | (z >> 2)
    terminal = guard(41*t+74)
    if not t:
        return terminal
    mask = (1 << t)-1
    shifts = [1 << r for r in range((t-1).bit_length())]
    result = []
    for c in reversed(terminal):
        x = a | b
        for shift in shifts:
            x ^= x >> shift
        if c == "1":
            x ^= mask
        a, b = x, a
        result.append(str(a & 1))
    return "".join(reversed(result))


@dataclass(frozen=True)
class Chamber:
    plan: Plan
    port: int
    due: int
    row: Row


def chamber(p):
    if p.command < 3 or not p.armed:
        raise ValueError("the joint demonstration needs an enabled port at command ≥3")
    t = p.tick+1
    j, due = geometry(t+1, p.n)
    suffix = bits(_pair(_date(p.start, p.command)), p.rank+1)[::-1]
    west = strip(0, j-32-42*(t+1))+lower(int(suffix[::-1], 2), t)
    if len(west) != j-t:
        raise AssertionError("incorrect upper splice")
    return Chamber(p, j, due, Row(west+suffix, 0, WEST_TAIL))


@dataclass(frozen=True)
class Reading:
    contact: tuple
    before_flip: str
    high: bool
    first: int | None
    collisions: tuple
    mark: str
    backend: str


def replay(c, *, flip=False, repeats=3, backend="auto"):
    if repeats < 1:
        raise ValueError("need at least one collision")
    p, j = c.plan, c.port
    t, d = p.tick+1, p.rank-1
    shift = j-t+p.rank
    trigger = (t, j-74, 74+d+2)
    register = (t+1, j-32, 34)
    incoming = [(date, site+shift, 1) for date, site, _ in p.prior]
    stamps = tuple(wait(d)+(r << (p.command+2)) for r in range(repeats))
    outgoing = [(t+u, j+u, 4) for u in stamps]
    station = [(s, 73, 1) for s in range(c.due+1)]
    windows = sorted(set(station+incoming+outgoing+[trigger, register]))
    engine, data = sample(c.row, windows, backend, flip=(t, j) if flip else None)
    raw = dict(zip(windows, data))
    if any(int(raw[w]) != b for w, (_, _, b) in zip(incoming, p.prior)):
        raise AssertionError("lost an earlier tap")
    face = raw[trigger]
    if face[:74] != guard(74) or face[75:] != "0"*(d-1)+"11":
        raise AssertionError("not in the common chamber")
    high = bool(int(face[74]) ^ flip)
    if raw[register] != bits(PAD, 32)+("01" if high else "10"):
        raise AssertionError("head did not split")
    mark = marker(d, high)
    if any(raw[q] != mark for q in outgoing):
        raise AssertionError("incorrect four-cell collision")
    trace = "".join(raw[s] for s in station)
    first = detect(trace)
    if first != (c.due-252 if high else None):
        raise AssertionError(("wrong station", first))
    if not high and any(b != PLATE[s % 137] for s, b in enumerate(trace)):
        raise AssertionError("station disturbed on the low branch")
    return Reading((t, j), face[74:], high, first, tuple(t+u for u in stamps), mark, engine)


def main():
    if not EXE.is_file():
        raise SystemExit("run make orbit_fast for the full literal replay")
    for tape, rules in (("1", ("000001", "")), ("0000001", ("",)), ("0000000", ("",))):
        c = chamber(schedule(tape, rules, 6))
        for change in (False, True):
            print(tape, "flip" if change else "ordinary", replay(c, flip=change))


if __name__ == "__main__":
    main()
