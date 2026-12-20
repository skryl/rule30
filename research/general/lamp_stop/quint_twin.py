"""Two editable inputs, a generated XOR, and a 70-tick Boolean instruction."""

from dataclasses import dataclass

from research.general.lamp_stop import borrow_dock, quint, quint_alarm
from research.general.lamp_stop.quint_wire import Job, parse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.turn.hidden_tile_turn import MARKER

PERIOD = 70
DRIFT = -28
FRONT = ((0x330ce, 0x380e), (0xe3e3e, 0x2a69), (0x00f8f, 0x0c09), (0xbbf8f, 0x3a62))
ALPHA = ((0x3e94, 0x3eccc), (0x06b4, 0xb8ecc), (0x2fcf, 0xccee3), (0x3e94, 0x3eccc),
         (0x3e94, 0x3eccc), (0x2fcf, 0xccee3), (0x3435, 0xc3bbb), (0x3e94, 0x3eccc))
BETA = ((0x1a20, 0xeeee0), (0x0f27, 0xb33b3), (0x3ef7, 0xfb3e3), (0x0890, 0xefbb0),
        (0x0690, 0xb33b0), (0x0f27, 0xb33b3), (0x0cf2, 0xf8f8e), (0x13fe, 0xf8ffe))


def cards(mask):
    i = min(mask, 15-mask)
    a, p = ALPHA[i]
    b, q = BETA[i]
    return FRONT+((0xcc0ce, a), (p, b), (q, quint.INITIAL[1 if mask & 1 else 3]))


CARDS = {m: cards(m) for m in range(16)}


def time(n):
    return PERIOD*n+7


def origin(n):
    return borrow_dock.port(time(n))+8-DRIFT*n


def install(jobs, bit=0, *, j=0, east="0", alarm=False):
    if bit not in (0, 1):
        raise ValueError("expected one initial bit")
    jobs = tuple(jobs)
    if alarm:
        j = origin(len(jobs))
        data = quint_alarm.endcap(time(len(jobs)), False, False)
    else:
        data = ""
    align = "1" if j % 2 == 0 else ""
    for job in reversed(jobs):
        data = quint._prepare((job.mask,), CARDS, data, align)
        if data[-1] != "0":
            raise AssertionError("expected empty input site")
        data = data[:-1]+str(int(job.operand))
    data += quint._bits(quint.INITIAL[1 if bit else 3])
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
    pairs: str
    date: int | None
    hits: tuple[int, ...]


def replay(jobs, bit=0, *, j=0, east="0", alarm=False, flip=None, scan=False, backend="auto"):
    """Read the pins and intermediate state. A flip=(job, pin) is applied after reading."""
    jobs = tuple(jobs)
    x = install(jobs, bit, j=j, east=east, alarm=alarm)
    if alarm:
        j = origin(len(jobs))
    edit = None
    if flip is not None:
        k, pin = flip
        sites = {"input": (0, -4), "operand": (0, -14), "command": (20, -13)}
        if k not in range(len(jobs)) or pin not in sites:
            raise ValueError("expected an instruction index and pin")
        tick, site = sites[pin]
        edit = PERIOD*k+tick, j+DRIFT*k+site
    inputs, operands, commands, pairs = [], [], [], []
    for i in range(len(jobs)+1):
        t, k = PERIOD*i, j+DRIFT*i
        inputs.append((t, k-4, 1))
        if i < len(jobs):
            operands.append((t, k-14, 1))
            commands.append((t+20, k-13, 1))
            pairs.append((t+40, k-29, 14))
    alerts, date = [], None
    if alarm:
        date = borrow_dock.date(time(len(jobs)))
        alerts = [(t, borrow_dock.SITE, len(MARKER))
                  for t in range(0 if scan else date-1, date+2)]
    windows = sorted(inputs+operands+commands+pairs+alerts)
    engine, raw = sample(x, windows, backend, flip=edit)
    reads = dict(zip(windows, raw, strict=True))
    labels = {quint._bits(word): str(i) for i, word in enumerate(quint.INITIAL)}

    def bits(keys):
        return "".join(reads[k] for k in keys)

    return Result(engine, bits(inputs), bits(operands), bits(commands),
                  "".join(labels.get(reads[k], "?") for k in pairs),
                  date, tuple(k[0] for k in alerts if reads[k] == MARKER))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("jobs", type=parse, nargs="*", help="e.g. XOR:1 AND:0 0xa:1")
    cli.add_argument("--bit", type=int, default=0, choices=(0, 1))
    cli.add_argument("--alarm", action="store_true")
    cli.add_argument("--scan", action="store_true")
    cli.add_argument("--flip", nargs=2, metavar=("INDEX", "PIN"))
    args = cli.parse_args()
    flip = (int(args.flip[0]), args.flip[1]) if args.flip else None
    print(replay(args.jobs, args.bit, alarm=args.alarm, scan=args.scan, flip=flip))
