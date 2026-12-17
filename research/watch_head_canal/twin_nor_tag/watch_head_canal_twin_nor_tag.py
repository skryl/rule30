"""Read the cyclic tag tapes that a two-register program hands to the NOR panel."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.watch_head_canal.twin_nor import watch_head_canal_twin_nor as nor
from research.watch_head_canal.twin_gate_rail.watch_head_canal_twin_gate_rail import ends

TIMES = (0, 1, 7, 8, 10, 16, 19, 21)
PROGRAM = ("0", "1", "01")


def time(k):
    if k < 8:
        return TIMES[k]
    lap, phase = divmod(k-8, 3)
    return 73+13*lap+(0, 5, 12)[phase]


def display(row, k):
    """One row at a time. row[0] is site -3 and row[36] is site +33."""
    def x(i):
        return row[i+3]

    def inv(i):
        return "1" if x(i) == "0" else "0"

    def slot(i, word):
        return word if x(i) == "1" else ""

    if k == 0:
        return inv(33)+inv(29)+x(2)
    if k == 1:
        return x(28)+x(1)+slot(32, x(3))
    if k == 2:
        return x(4)+slot(30, x(1))+slot(29, x(4))
    if k == 3:
        return slot(25, x(29))+x(27)+x(29)+(x(3) if x(29) == "0" else "")
    if k == 4:
        return slot(25, x(4))+slot(29, x(1)+x(4))+slot(30, inv(29))
    if k == 5:
        return x(25)+slot(23, x(2))+slot(28, x(23))
    if k == 6:
        return x(22)+slot(26, x(3))+x(1)
    if k == 7:
        return slot(25, x(24))+x(21)
    if (k-8) % 3 == 0:
        return "" if x(-3) == "1" else "01" if x(2) == "1" else "1"
    if (k-8) % 3 == 1:
        return "1" if x(1) == "1" else "01"
    return x(-2)


def advance(w, k):
    if not w:
        raise ValueError("cannot advance the empty tape")
    return w[1:]+(PROGRAM[k % 3] if w[0] == "1" else "")


def check(rows, w, commands):
    """Read raw tapes and independently run the source machine to check them."""
    tapes = []
    for k in range(commands+1):
        observed = display(rows[time(k)], k)
        assert observed == w, (k, observed, w)
        tapes.append(observed)
        if not observed:
            break
        w = advance(w, k)
    local = ends("".join(s[0] for s in rows))
    assert local == (86 if not tapes[-1] else None)
    return tuple(tapes), local


@dataclass(frozen=True)
class Run:
    program: nor.Run
    start: int
    origin: int
    tapes: tuple[str, ...]
    local: int | None


def replay(initial, fs, *, commands=26, n=0, right="0", flips=(), backend="auto"):
    if commands < 11:
        raise ValueError("request at least 11 commands")
    fs, flips = tuple(fs), tuple(flips)
    r = nor.replay(initial, fs, n=n, right=right, flips=flips, backend=backend)
    x = nor.board(initial, fs, n=n, right=right, backend=backend)
    t, b = 157*len(fs), nor.source(len(fs), n)
    windows = [(t+i, b-3, 37) for i in range(time(commands)+1)]
    _, words = sample(x, windows, backend, flips=r.flips)
    rows = list(words)
    # Samples are pre-intervention on the same tick.
    first = list(rows[0])
    for tick, site in r.flips:
        if tick == t:
            first[site-b+3] = str(1-int(first[site-b+3]))
    rows[0] = "".join(first)
    w = "".join(str(1-int(j)) for j in r.final)+"1"
    tapes, alarm = check(rows, w, commands)
    assert (alarm is None) == (r.alarm is None)
    return Run(r, t, b, tapes, None if alarm is None else t+alarm)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("initial", nargs="?", default="00")
    cli.add_argument("maps", nargs="*", help="four base-four digits for 00,01,10,11")
    cli.add_argument("--flip", nargs=2, action="append", default=[], metavar=("ROUND", "PIN"))
    cli.add_argument("--n", type=int, default=0)
    cli.add_argument("--right", default="0")
    cli.add_argument("--commands", type=int, default=26)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    r = replay(args.initial, args.maps, commands=args.commands, n=args.n,
               right=args.right, backend=args.backend,
               flips=[(int(k), pin) for k, pin in args.flip])
    print(r.program.runner, "edits", r.program.flips)
    for s in r.program.stations:
        print("tick", s.tick, "site", s.site, "pair", s.pair)
    for k, tape in enumerate(r.tapes):
        print("tick", r.start+time(k), "command", k, "tape", tape or "empty")
    print("first 1001 at site", r.origin-3, "tick", r.local)
    print("first 1001 at site -3 tick", r.program.alarm)
