"""Two first-empty times or permanent silence for the same generated tag outlet."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan_trip import cyclic_scan_trip as trip
from research.cyclic.scan_twin import cyclic_scan_twin as twin
from research.general.orbits.orbits import first, sample
from research.watch_head_canal.twin_gate_rail.watch_head_canal_twin_gate_rail import ends
from research.watch_head_canal.twin_nor_tag.watch_head_canal_twin_nor_tag import advance, display as link

TIMES = (0, 1, 2, 20, 22, 164, 165, 166, 167, 168, 169)


def time(k):
    if k < 11:
        return TIMES[k]
    lap, phase = divmod(k-11, 3)
    return 221+13*lap+(0, 5, 12)[phase]


def tape(pair):
    return str(1-int(pair[1]))+"1"+str(1-int(pair[0]))+"0"


def display(row, k):
    """Sites -3 through +105 of one row, relative to the Trip outlet."""
    def x(i):
        return row[3+i]

    def inv(i):
        return "1" if x(i) == "0" else "0"

    def slot(i, s):
        return s if x(i) == "1" else ""

    if k == 0:
        return inv(101)+x(72)+inv(105)+x(70)
    if k == 1:
        return x(71)+x(104)+x(73)+slot(100, x(73))
    if k == 2:
        high = x(101) == "1"
        return (x(103) if high else inv(103))+x(72)+x(101)+("" if high else x(73))
    if k == 3:
        word = x(73)+x(71)
        return x(73)+slot(91, word+word)+(x(71) if x(90) == "0" else "")+slot(93, word)
    if k == 4:
        return slot(89, x(78))+x(73)+slot(91, x(78)+x(73))
    if k == 5:
        return x(25)+slot(23, x(22)+x(1))
    if k == 6:
        return x(26)+x(2)+slot(23, x(1)+x(2))
    if k == 7:
        return slot(23, x(2)+x(1))+slot(27, x(2))
    if k == 8:
        return slot(22, x(3)+x(1))+slot(23, x(1))
    if k == 9:
        return x(21)+slot(22, x(4))
    if k == 10:
        return x(21)+slot(26, x(1))
    return link(row, k)


def verify(rows, pair, commands):
    w = tape(pair)
    tapes = []
    for k in range(commands+1):
        s = display(rows[time(k)], k)
        assert s == w, (k, s, w)
        tapes.append(s)
        if not s:
            break
        w = advance(w, k)
    event = ends("".join(s[0] for s in rows[174:]))
    local = None if event is None else 174+event
    assert local == (None if tapes[-1] else time(len(tapes)-1))
    return tuple(tapes), local


@dataclass(frozen=True)
class Readings:
    backend: str
    tapes: tuple[str, ...]
    local: int | None
    absolute: int | None


def observe(x, t, d, n, final, edits, commands, backend):
    if commands < 14:
        raise ValueError("request at least 14 terminal commands")
    windows = [(t+i, d-3, 109) for i in range(time(commands)+1)]
    name, rows = sample(x, windows, backend, flips=edits)
    start = list(rows[0])
    for tick, site in edits:
        if tick == t:
            start[site-d+3] = str(1-int(start[site-d+3]))
    rows[0] = "".join(start)
    tapes, local = verify(rows, final, commands)
    _, absolute = first(x, "1001", t+234+129*n, backend, site=-3, vertical=True, flips=edits)
    assert absolute == (None if local is None else t+local+129*n)
    return Readings(name, tapes, None if local is None else t+local, absolute)


def replay(initial, fs, *, m=0, right="0", flips=(), commands=26, backend="auto"):
    fs, flips = tuple(fs), tuple(flips)
    x = trip.seed(initial, fs, extension=m, right=right, backend=backend)
    g = trip.layout(len(fs), extension=m)
    edits = twin.changes(len(fs)+1, flips, j=g.j)
    _, words = sample(x, twin.slots(fs, j=g.j), backend, flips=edits)
    stations, _ = twin.decode(iter(words), initial, fs, flips, j=g.j)
    z = int(stations[-1].pair, 2)
    z ^= 2*((len(fs), "a") in flips)+((len(fs), "b") in flips)
    return observe(x, g.station, g.d, g.n, f"{z:02b}", edits, commands, backend)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("initial", nargs="?", default="00")
    cli.add_argument("maps", nargs="*")
    cli.add_argument("--flip", nargs=2, action="append", default=[], metavar=("ROUND", "PIN"))
    cli.add_argument("--m", type=int, default=0)
    cli.add_argument("--right", default="0")
    cli.add_argument("--commands", type=int, default=26)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    r = replay(args.initial, args.maps, m=args.m, commands=args.commands,
               right=args.right, flips=[(int(k), pin) for k, pin in args.flip],
               backend=args.backend)
    print(r.backend)
    for k, s in enumerate(r.tapes):
        print("tick", 157*len(args.maps)+time(k), "command", k, "tape", s or "empty")
    print("local alarm", r.local, "site -3 alarm", r.absolute)
