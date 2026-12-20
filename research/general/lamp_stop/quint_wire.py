"""Generate a live binary command, consume it, then use the result again."""

from dataclasses import dataclass

from research.general.lamp_stop import borrow_dock, quint, quint_alarm, quint_binary, quint_merge
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.turn.hidden_tile_turn import MARKER

PERIOD = 522
DRIFT = -208
WIRE = ((0x330ce, 0x02c3), (0xeec3b, 0x23f7), (0x3e3e3, 0x594d))
MASKS = {"ZERO": 0, "NOR": 1, "XOR": 6, "NAND": 7, "AND": 8, "XNOR": 9,
         "COPY": 10, "KEEP": 12, "OR": 14, "ONE": 15}


@dataclass(frozen=True)
class Job:
    """Mask bits in order 00, 01, 10, 11, least significant first."""
    mask: int
    operand: int

    def __post_init__(self):
        if self.mask not in range(16) or self.operand not in (0, 1):
            raise ValueError("expected a mask in 0 through 15 and one operand bit")

    def table(self, b, o):
        return (self.mask >> (2*b + o)) & 1

    def program(self):
        """Register transformation. Independent of the operand and state."""
        values = (self.table(1, 0), self.table(0, 0), 0, self.table(0, 1), self.table(1, 1))
        return quint_merge.code(tuple(1 if b else 3 for b in values))


def parse(value):
    name, bit = value.upper().split(":")
    return Job(MASKS[name] if name in MASKS else int(name, 0), int(bit))


def patch(b, o, *, j=0, left="0", right="0"):
    """The isolated command generator with both literal pins exposed."""
    if b not in (0, 1) or o not in (0, 1):
        raise ValueError("expected two bits")
    value = 0x8316ca011b6163d56e + (int(b) << 68) + (1-int(o))
    return Row(f"{value:073b}"[::-1], j-72, left, right)


def time(n):
    return PERIOD*n+7


def origin(n):
    return borrow_dock.port(time(n))+8-DRIFT*n


def _job(job, tail, align):
    """Prewind only the low branch. Lean verifies both on this same west."""
    data = quint._prepare(job.program(), quint_merge.CARDS, tail, align)
    data = quint._prepare("0", {"0": quint_binary.CARDS["0"][:6]}, data, align)
    if data[-1] != "0":
        raise AssertionError("unexpected empty command bit")
    boundary = data[:-1]+str(int(job.operand))+quint._bits(quint_binary.INITIAL[0])
    clock = "".join(str(0x3b0fbb >> (2*i) & 3) for i in range(12))
    data = _inverse(align+boundary, 12, clock)[len(align):]
    for i, (pressure, word) in enumerate(reversed(WIRE)):
        width = 16 if i == 0 else 14
        target = align+data+f"{word:0{width}b}"[::-1]
        data = _inverse(target, 10, quint._clock(pressure))[len(align):]
    return data


def install(jobs, b=0, *, j=0, east="0", alarm=False):
    """Initialize a finite checkerboard/blank program, optionally with alarm."""
    if b not in (0, 1):
        raise ValueError("expected one initial bit")
    jobs = tuple(jobs)
    if alarm:
        j = origin(len(jobs))
        data = quint_alarm.endcap(time(len(jobs)), False, False)
    else:
        data = ""
    align = "1" if j % 2 == 0 else ""
    for job in reversed(jobs):
        data = _job(job, data, align)
    data += quint._bits(quint.INITIAL[1 if b else 3])
    start = j+1-len(data)
    if alarm and start != borrow_dock.limit(time(len(jobs))):
        raise AssertionError("misaligned western checkerboard")
    return Row(data, start, "10" if j % 2 == 0 else "01", east)


@dataclass(frozen=True)
class Result:
    engine: str
    inputs: str
    operands: str
    commands: str
    retained: str
    accounts: str
    date: int | None
    hits: tuple[int, ...]


def replay(jobs, b=0, *, j=0, east="0", alarm=False, flip_command=None, scan=False,
           backend="auto"):
    """Read the command before any diagnostic flip, then observe its effects."""
    jobs = tuple(jobs)
    x = install(jobs, b, j=j, east=east, alarm=alarm)
    if alarm:
        j = origin(len(jobs))
    flip = None
    if flip_command is not None:
        if flip_command not in range(len(jobs)):
            raise ValueError("invalid command index")
        flip = (PERIOD*flip_command+42, j+DRIFT*flip_command-30)
    branches, operands, ports, accounts = [], [], [], []
    for i in range(len(jobs)+1):
        t, k = PERIOD*i, j+DRIFT*i
        branches.append((t, k-4, 1))
        if i < len(jobs):
            operands.append((t, k-72, 1))
            ports.append((t+42, k-30, 15))
            accounts.append((t+102, k-53, 14))
    alerts = []
    date = None
    if alarm:
        date = borrow_dock.date(time(len(jobs)))
        alerts = [(t, borrow_dock.SITE, len(MARKER))
                  for t in range(0 if scan else date-1, date+2)]
    windows = sorted(branches+operands+ports+accounts+alerts)
    engine, raw = sample(x, windows, backend, flip=flip)
    reads = dict(zip(windows, raw, strict=True))

    def labels(keys, reg):
        names = {quint._bits(word): str(i) for i, word in enumerate(reg.INITIAL)}
        return "".join(names.get(reads[k][-14:], "?") for k in keys)

    return Result(engine, "".join(reads[k] for k in branches),
                  "".join(str(1-int(reads[k])) for k in operands), "".join(reads[k][0] for k in ports),
                  labels(ports, quint_binary), labels(accounts, quint), date,
                  tuple(k[0] for k in alerts if reads[k] == MARKER))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("jobs", type=parse, nargs="*", help="e.g. XOR:1 AND:0 0xa:1")
    cli.add_argument("--bit", type=int, default=0, choices=(0, 1))
    cli.add_argument("--alarm", action="store_true")
    cli.add_argument("--scan", action="store_true")
    cli.add_argument("--flip-command", type=int)
    args = cli.parse_args()
    print(replay(args.jobs, args.bit, alarm=args.alarm, scan=args.scan,
                 flip_command=args.flip_command))
