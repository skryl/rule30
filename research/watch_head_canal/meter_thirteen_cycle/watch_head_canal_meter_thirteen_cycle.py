"""Stationary empty-tape alarm for the (0, 1, 01) cyclic-tag family ab1."""
import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head_canal.meter_thirteen.watch_head_canal_meter_thirteen import installed
from research.watch_head_canal.meter_thirteen_two.watch_head_canal_meter_thirteen_two import PAIRS, _set, seed

PROGRAM = Program(("0", "1", "01"))
RHYTHM = "1010110001101"
CONTACTS = (6, 1, -2)


def time(k):
    if k < 8:
        return k
    lap, phase = divmod(k-8, 3)
    return 8+13*lap+(0, 5, 12)[phase]


def read(view, k, *, alternate=False):
    """Read one physical row. Index 0 of the window is site −3."""
    def x(i):
        return int(view[i+3])

    def slot(v, b):
        return str(b) if v else ""

    if k == 0:
        return f"{x(6)}{x(10)}{x(11)}"
    if k == 1:
        return f"{x(9)}{x(8)}"+slot(not x(7), x(6))
    if k == 2:
        return str(x(3))+slot(x(6), x(9))+slot(not x(10), x(4))
    if k == 3:
        return slot(not x(7), x(1))+slot(x(11), x(2))+f"{x(1)}{x(2)}"
    if alternate:
        if k == 4:
            return (slot(not x(12), 1-x(6))+str(x(6))
                    +slot(not x(6) or not x(12), 1-x(6)))
        if k == 5:
            return (slot(x(5), x(9))+slot(x(13), x(2))
                    +slot(not x(5) or not x(9), 1-x(9)))
        if k == 6:
            return (slot(not x(6), 1-x(14))+str(1-x(6))
                    +slot(x(6), x(14))+slot(x(6) and not x(14), x(1)))
        if k == 7:
            return slot(x(15), x(7))+str(1-x(7))
    if k == 4:
        return (str(1-x(10))+slot(x(8), x(1))+slot(x(10), x(2))
                +slot(not x(12), 1-x(6)))
    if k == 5:
        return str(1-x(7))+slot(x(7), x(2))+slot(x(13), x(5))
    if k == 6:
        return str(1-x(6))+slot(x(6), x(14))+slot(not x(14), x(1))
    if k == 7:
        return slot(x(15), x(5))+str(1-x(5))
    phase = (k-8) % 3
    if phase == 0:
        if x(-3):
            return ""
        return "1" if x(6) else "01"
    if phase == 1:
        return "1" if x(1) else "01"
    return str(x(-2))


@dataclass(frozen=True)
class Run:
    runner: str
    edits: tuple[tuple[int, int], ...]
    tapes: tuple[str, ...]
    rhythm: str
    alarm: int | None


def replay(data="11", *, first=None, writes=None, laps=3, stop=None, site=6,
           right="0", backend="auto"):
    """One autonomous replay, or a comparison with explicitly listed edits."""
    if data not in PAIRS or any(p is not None and p not in PAIRS for p in (first, writes)):
        raise ValueError("each input or assignment must contain two bits")
    first = data if first is None else first
    writes = first if writes is None else writes
    if laps < 1 or site not in CONTACTS:
        raise ValueError("expected positive lap count and a site in (6, 1, -2)")
    edits = []
    _set(edits, data, first, 1, (7, 9))
    _set(edits, first, writes, 2, (6, 10))
    if stop is not None:
        if stop < 0 or writes == "11":
            raise ValueError("the lap test needs a continuing history and nonnegative lap")
        command = 8+3*stop+CONTACTS.index(site)
        edits.append((time(command), site))
        laps = stop+1
    last = 11 if writes == "11" else 8+3*laps
    row = installed(seed(data), right)
    runner, views = sample(row, ((t, -3, 19) for t in range(time(last)+1)), backend, flips=edits)
    # sample observes a tick immediately before its diagnostic changes.
    for t, i in edits:
        view = views[t]
        views[t] = view[:i+3]+str(1-int(view[i+3]))+view[i+4:]

    # The alarm reads no command, tick number, or tag tape.
    rhythm = "".join(v[0] for v in views)
    start = rhythm.find("1001")
    alarm = None if start < 0 else start+3
    miss = next((t for t, b in enumerate(rhythm) if b != RHYTHM[t % 13]), None)
    assert miss == alarm

    # Use the extra two-input occupancy tests only to inspect a second substitution.
    tapes = tuple(read(views[time(k)], k, alternate=first != writes) for k in range(last+1))
    if first == writes:
        assert tapes == tuple(read(views[time(k)], k, alternate=True) for k in range(last+1))
    expected = [w for _, w in PROGRAM.states(writes+"1", last)]
    expected[0] = data+"1"
    expected[1] = list(PROGRAM.states(first+"1", 1))[1][1]
    if stop is not None:
        # A single test edit replaces the current suffix with a terminal one.
        expected[command:] = ["01", "1", "0", ""][CONTACTS.index(site):]
    assert tapes == tuple(expected)
    assert alarm == (time(last) if not tapes[-1] else None)
    return Run(runner, tuple(edits), tapes, rhythm, alarm)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", choices=PAIRS, help="two variable bits a and b in ab1")
    cli.add_argument("--first", choices=PAIRS, help="set the tick-1 pair")
    cli.add_argument("--writes", choices=PAIRS, help="set the tick-2 generated pair")
    cli.add_argument("--laps", type=int, default=3)
    cli.add_argument("--stop", type=int, help="flip one site in this zero-based continuing lap")
    cli.add_argument("--site", type=int, choices=CONTACTS, default=6)
    cli.add_argument("--right", default="0", help="period starting at site +20")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    if args.stop is not None and args.data is None:
        cli.error("--stop requires a continuing --data example")
    for pair in PAIRS if args.data is None else (args.data,):
        result = replay(pair, first=args.first, writes=args.writes, laps=args.laps,
                        stop=args.stop, site=args.site, right=args.right, backend=args.backend)
        words = [w or "ε" for w in result.tapes]
        if len(words) > 32:
            words = words[:11]+["…"]+words[-7:]
        print(pair+"1", result.runner, "edits", result.edits, "tapes", " → ".join(words),
              "first 1001", result.alarm)
