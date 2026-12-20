"""Install and replay the fixed 193-cell Rule 30 alarm for a period-34 pulse."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit.grid_revisit_phase import lanes, relation
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow import hidden_tile_follow_bridge as bridge
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.turn import hidden_tile_turn as turn


@dataclass(frozen=True)
class Dock:
    deadline: int
    phase: int

    @property
    def size(self):
        return (11*(self.deadline+78+69)+49)//10

    @property
    def port(self):
        return 10*self.size + 118

    @property
    def seam(self):
        return self.port - self.deadline

    @property
    def date(self):
        return self.deadline + 68*self.size + 158


def chain(dock):
    """The final inversion gate and one-shot detector."""
    n = dock.size
    target = turn._stripe(-198, -194) + turn.MARKER[:-1]
    tape = turn._inverse(target, 1, "00") + "001"
    cold = (turn.WORDS[0]*(3*n+1))[-(78*n+1):]
    terminal = turn._inverse(tape, 68*n+10, turn.DRIVE) + cold
    gate = turn._under(terminal, 69) + turn.packet("I")
    return turn._under(gate, 78) + turn.packet("N")


@lru_cache(maxsize=3)
def west(dock):
    """Build only the receiver, determined by the deadline and phase."""
    data = chain(dock)
    d = dock.deadline
    tone = "".join(str(phase.pair(dock.phase+k)) for k in range(d))
    result = turn._inverse(data, d, tone) if d else data
    if dock.seam-len(result) != -202-4*(dock.date-1):
        raise AssertionError("incorrect western extent")
    return result


def install(select="", zero="", one="", *, source=None):
    """Optional source=(a,b,c,f) connects the two-stage controller to the slots."""
    u, v = lanes(select, zero, one)
    n = len(select)
    if source is None:
        east = phase.install(u, v)
        dock = Dock(8650*n, 18+156*n)
    else:
        a, b, c, f = source
        east = bridge.install(a, b, c, f, u, v)
        dock = Dock(4213+8650*n, 55+156*n)
    prefix = west(dock)
    return Row(prefix+east.data, dock.seam-len(prefix), "01", "0"), dock


@dataclass(frozen=True)
class Report:
    engine: str
    date: int
    controller: tuple[int, int] | None
    input_bit: int
    inverted: int
    reports: tuple[int, ...]


def replay(select="", zero="", one="", *, source=None, flip=False, scan=False, backend="auto"):
    """Check three alarm ticks by default. Choose scan to test every tick through date+1."""
    if flip and source is None:
        raise ValueError("the tick-155 flip needs a controller")
    row, dock = install(select, zero, one, source=source)
    d, port = dock.deadline, dock.port
    probes = [(d, port, 1), (d+78, port-59, 1)]
    change = None
    if source is not None:
        site = dock.seam + 5442 + 11472*len(select)
        probes += [(155, site, 1), (375, site, 1)]
        if flip:
            change = (155, site)
    ticks = range(0 if scan else dock.date-1, dock.date+2)
    alarms = [(t, -194, len(turn.MARKER)) for t in ticks]
    windows = sorted(probes+alarms)
    engine, values = sample(row, windows, backend, flip=change)
    read = dict(zip(windows, values, strict=True))
    reports = tuple(t for t, i, w in alarms if read[t, i, w] == turn.MARKER)
    inputs = [int(read[key]) for key in probes]
    # Only the independent check below evaluates the target predicate.
    accept = all((u if s == "1" else z) == "1" for s, z, u in zip(select, zero, one, strict=True))
    controller = None
    if source is not None:
        a, b, c, f = source
        controller = (inputs[2], inputs[3])
        if controller != (a | b, ((a | b) ^ int(flip)) & c):
            raise AssertionError(("controller", controller))
        accept = accept and not (controller[1] and f)
    if inputs[:2] != [1-int(accept), int(accept)] or reports != ((dock.date,) if accept else ()):
        raise AssertionError((inputs, reports, accept, dock.date))
    return Report(engine, dock.date, controller, inputs[0], inputs[1], reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left", nargs="?", default="")
    parser.add_argument("right", nargs="?", default="")
    parser.add_argument("--disjoint", action="store_true")
    parser.add_argument("--source", type=int, choices=(0, 1), nargs=4, metavar=("A","B","C","F"))
    parser.add_argument("--flip", action="store_true", help="diagnostic after the first OR")
    parser.add_argument("--scan", action="store_true", help="check the detector every tick to date+1")
    args = parser.parse_args()
    run = replay(*relation(args.left, args.right, disjoint=args.disjoint),
                 source=args.source, flip=args.flip, scan=args.scan)
    print(run.engine, "diagnostic" if args.flip else "ordinary orbit")
    if run.controller:
        print("ticks 155 and 375 read", *run.controller)
    print("receiver input", run.input_bit, "inverted", run.inverted)
    print("alarm check through", run.date+1, "every tick" if args.scan else "last three ticks")
    print("observed matches", run.reports)
