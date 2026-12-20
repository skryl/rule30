"""Run a Three increment, a five-state conversion and generated commands together."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_visit_three as three
from research.general.lamp_stop import borrow_dock as dock
from research.general.lamp_stop import meter_overflow, quint, quint_alarm, quint_wire as wire
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse


@dataclass(frozen=True)
class Board:
    west: str
    j: int
    delay: int
    deadline: int

    def install(self, k):
        """Only the three literal input cells to the east depend on k."""
        source = three.compact(k)
        return Row(self.west+source.data, dock.limit(self.deadline), "01", source.right)


@lru_cache(maxsize=4)
def prepare(jobs, mode="wrap", invert=0):
    """Compile from commands only. Choose the three-bit input after compilation."""
    if (mode, invert) not in meter_overflow.CHOICES:
        raise ValueError("choose wrap or high and a binary polarity")
    plate, pairs = meter_overflow.CHOICES[mode, invert]
    d = len(pairs)
    deadline = d+90+wire.time(len(jobs))
    j = dock.port(deadline)+8-wire.DRIFT*len(jobs)+36
    data = quint_alarm.endcap(deadline, False, False)
    for job in reversed(jobs):
        data = wire._job(job, data, "")
    data = quint._prepare("QQP", quint.CARDS, data)
    # The last bit of the 14-cell state is supplied by Three in the actual run.
    data += quint._bits(0x262)[:-1]
    west = _inverse(data, d, pairs) + f"{plate:0{d+1}b}"
    if dock.limit(deadline)+len(west) != j+1:
        raise AssertionError("terminal misaligned")
    return Board(west, j, d, deadline)


@dataclass(frozen=True)
class Result:
    engine: str
    operand: int
    generated: int
    conversion: str
    inputs: str
    operands: str
    commands: str
    date: int
    hits: tuple[int, ...]
    following: tuple[int, ...]


def replay(k, jobs, mode="wrap", invert=0, *, flip_high=False, flip_command=None,
           reuse=False, scan=False, backend="auto"):
    """Sample the one orbit. A diagnostic flip occurs after the indicated read."""
    jobs = tuple(jobs)
    board = prepare(jobs, mode, invert)
    x = board.install(k)
    d, j = board.delay, board.j
    flip = (5, j+6) if flip_high else None
    if flip_command is not None:
        if flip_high or flip_command not in range(len(jobs)):
            raise ValueError("one intervention at most, at a valid command")
        flip = d+90+wire.PERIOD*flip_command+42, j-36+wire.DRIFT*flip_command-30
    source = [(t, j+1+t, 5) for t in (0, 5)]
    if reuse:
        source.extend((t, j+1+t, 5) for t in (three.PERIOD, three.PERIOD+5))
    steps = [(d+quint.PERIOD*i, j+quint.DRIFT*i-13, 14) for i in range(4)]
    inputs, operands, commands = [], [], []
    for i in range(len(jobs)+1):
        t, p = d+90+wire.PERIOD*i, j-36+wire.DRIFT*i
        inputs.append((t, p-4, 1))
        if i < len(jobs):
            operands.append((t, p-72, 1))
            commands.append((t+42, p-30, 1))
    date = dock.date(board.deadline)
    alerts = [(t, dock.SITE, len(dock.MARKER))
              for t in range(0 if scan else date-1, date+2)]
    windows = sorted(source+steps+inputs+operands+commands+alerts)
    engine, cells = sample(x, windows, backend, flip=flip)
    reads = dict(zip(windows, cells, strict=True))
    labels = {quint._bits(word): str(i) for i, word in enumerate(quint.INITIAL)}
    labels[quint._bits(0x262)] = "0"
    values = [three.read(reads[s]) for s in source]
    return Result(engine, values[0], values[1], "".join(labels[reads[s]] for s in steps),
                  "".join(reads[s] for s in inputs), "".join(str(1-int(reads[s])) for s in operands),
                  "".join(reads[s] for s in commands), date,
                  tuple(s[0] for s in alerts if reads[s] == dock.MARKER), tuple(values[2:]))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int, choices=range(8))
    cli.add_argument("jobs", nargs="*", type=wire.parse, help="e.g. XOR:1 OR:0 0x5:0")
    cli.add_argument("--mode", choices=("wrap", "high"), default="wrap")
    cli.add_argument("--invert", action="store_true")
    cli.add_argument("--reuse", action="store_true")
    cli.add_argument("--scan", action="store_true", help="check each tick through date+1")
    intervention = cli.add_mutually_exclusive_group()
    intervention.add_argument("--flip-high", action="store_true")
    intervention.add_argument("--flip-command", type=int)
    args = cli.parse_args()
    print(replay(args.k, args.jobs, args.mode, args.invert, reuse=args.reuse, scan=args.scan,
                 flip_high=args.flip_high, flip_command=args.flip_command))
