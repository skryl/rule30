"""Generate both phase and delay coordinates and feed the physical four-state wheel."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.grid_revisit.grid_revisit_phase_alarm import Dock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_bridge import LINK, station
from research.hidden_tile.follow.hidden_tile_follow_phase import CODE, effective, layers, pair
from research.hidden_tile.follow.hidden_tile_follow_unary import PLATES, fields
from research.hidden_tile.turn import hidden_tile_turn as turn


def time(n):
    return 3163+3742*n


def wire(a, b, c, program):
    if any(op not in PLATES for op in program):
        raise ValueError("use H, N, 0 and 1 for the unary program")
    data = [f"{LINK:01193b}"[::-1]+station(a, b, c).data]
    data.append(f"{layers(1)[3]:01194b}"[::-1])
    data.append(f"{layers(1)[16]:01194b}"[::-1])
    for k, op in enumerate(program):
        data.append(f"{fields(op)[(29+32*k)%34]:03789b}"[::-1])
        data.append(f"{layers(1)[(48+32*k)%34]:01194b}"[::-1])
    return "".join(reversed(data))


@lru_cache(maxsize=4)
def west(n, m, alarm, code):
    dock = Dock(time(n)+2647*m+6106, 95)
    target = wheel.receiver(dock.deadline, m, alarm=alarm, program=code)
    tone = "".join(str(pair(29+32*n+t)) for t in range(time(n)))
    data = turn._inverse(target.data, time(n), tone)
    return data, target.start-4*time(n), dock


def install(a, b, c, program, m, *, alarm=True, code=None):
    """The whole western region is a function of sizes only."""
    if m < 0:
        raise ValueError("use a nonnegative number of revolutions")
    east = wire(a, b, c, program)
    data, start, dock = west(len(program), m, alarm, code)
    return Row(data+east, start, "01", "0"), dock


@dataclass(frozen=True)
class Report:
    engine: str
    source: tuple
    later: tuple
    states: tuple
    output: int
    date: int
    alarms: tuple | None


def replay(a, b, c, program, m=0, *, alarm=True, flip=False, code=None, backend="auto"):
    """When alarm=False, leave off the expensive fixed detector for a register-only test."""
    row, dock = install(a, b, c, program, m, alarm=alarm, code=code)
    n = len(program)
    D, t = dock.deadline, time(n)
    j = wheel.origin(D, m)
    k = j+962+1241*n
    source = [(155, k, 1), (375, k, 1), (1909, k-503, 1)]
    later = [(t-383+r, j+136+r, 1) for r in (0, 34)]
    probes = [(t+2647*i+r, j-935*i+r, 49) for i in range(m+1) for r in range(43)]
    raw = (t+2647*m+1393, dock.port+1542, 1)
    times = [(s, -194, len(turn.MARKER)) for s in range(dock.date-1, dock.date+2)]
    windows = sorted(source+later+probes+[raw]+(times if alarm else []))
    name, values = sample(row, windows, backend, flip=source[-1][:2] if flip else None)
    read = dict(zip(windows, values, strict=True))
    states = []
    for i in range(m+1):
        for r in range(43):
            word = int(read[t+2647*i+r, j-935*i+r, 49][::-1], 2)
            if effective(word) != pair(30+r):
                idx = wheel.EDGES["a"].index(30+r)
                size, token = CODE[wheel.STATE[(30+r)%34]]
                if word % (1 << size) != token:
                    raise AssertionError(("incorrect pulse", i, r))
                states.append(idx)
                break
    history = tuple(int(read[key]) for key in source)
    if history != (a | b, (a | b) & c, 1 ^ ((a | b) & c)):
        raise AssertionError(("incorrect source", history))
    # Evaluate the expected answer only after observing both coordinates.
    e = history[1] ^ int(flip)
    d = e
    for op in program:
        d = {"N": d ^ 1, "H": d, "0": 0, "1": 1}[op]
    expected = [2*e+1-d]
    for op in ("+"*m if code is None else code):
        expected.append(wheel.transition(expected[-1], op))
    if int(read[later[e]]) != d or states != expected:
        raise AssertionError(("incorrect register", d, states))
    output = int(read[raw])
    if output != int(states[-1] == 1):
        raise AssertionError(("incorrect decision", output))
    reports = None
    if alarm:
        reports = tuple(s for s, x, width in times if read[s, x, width] == turn.MARKER)
        if reports != (dock.date,)*output:
            raise AssertionError(("incorrect alarm", reports))
    return Report(name, history, (*later[e][:2], d), tuple(states), output, dock.date, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "abc":
        parser.add_argument(key, type=int, choices=(0, 1))
    parser.add_argument("program", help="H hold, N invert, 0 clear, 1 set")
    parser.add_argument("revolutions", type=int, nargs="?", default=0)
    parser.add_argument("--table", help="four output digits giving a map of 0,1,2,3")
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--alarm", action="store_true")
    args = parser.parse_args()
    code = wheel.library()[tuple(map(int, args.table))] if args.table else None
    print(replay(args.a, args.b, args.c, args.program, len(code) if code else args.revolutions,
                 flip=args.flip, alarm=args.alarm, code=code))
