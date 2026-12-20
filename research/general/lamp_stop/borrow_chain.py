"""Mixed word tests and scalar gates on a single Rule 30 orbit.

Input digits and displayed words are least-significant-bit first.
Only the test and observation routines use the arithmetic interpretation.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop import borrow, borrow_script as scalar
from research.general.lamp_stop import borrow_signed as signed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

# Order of both axes in Reset.select. The same 20 digits handle either
# starting control, even if all the other eastern sites are arbitrary.
CHOICES = ("clear", "first", "middle", "last", "both")
REQUESTS = (
    (
        "00000000112121212000",
        "00030030033333303303",
        "00000030301220232133",
        "00000003012202021200",
        "00003033303033303303",
    ),
    (
        "03030030033333303303",
        "00000000121212120123",
        "00030300300330300303",
        "00300300303000000303",
        "00000000301032120123",
    ),
    (
        "00000000301220232133",
        "00000300300330300303",
        "00000000112121232133",
        "00000030103200001120",
        "00000030030030000303",
    ),
    (
        "00000030302200021200",
        "30300300303000000303",
        "00000303022303231012",
        "00000001212121223220",
        "03033030330333330000",
    ),
    (
        "00003033300033303303",
        "00000000301032200123",
        "00000303300300303303",
        "00033030330333330000",
        "00000000001121212123",
    ),
)
ALL = "00000001121212102203"
PACKETS = ("0030300303", "3222013300")
STOP = "03310"
TAILS = ("2", "210", "12012")
PADS = ("12", "20202", "12121212")


def routed(pad, data):
    """Recover the earlier stream one staggered pair at a time."""
    final = bytearray()
    for state in reversed(pad):
        prev = int(state)
        word = bytearray()
        for d in data:
            high = prev >> 1
            b = (d & 1) ^ (high | (prev & 1))
            a = (d >> 1) ^ (b | high)
            word.append(2*a+b)
            prev = d
        final.append(prev)
        data = word
    return bytes(data), bytes(reversed(final))


def route(pad, data):
    return routed(pad, data)[0]


@dataclass(frozen=True)
class Query:
    bits: str
    mode: int = 2
    # None means the constant all-three setting.
    choices: tuple[str, str] | None = None

    def __post_init__(self):
        binary(self.bits)
        if self.mode not in range(3):
            raise ValueError("expected output index 0, 1 or 2")
        if self.choices is not None:
            if len(self.choices) != 2 or any(c not in CHOICES for c in self.choices):
                raise ValueError("expected two valid control settings")

    def request(self):
        if self.choices is None:
            return ALL
        a, b = (CHOICES.index(c) for c in self.choices)
        return REQUESTS[a][b]

    def head(self):
        return bytes(map(int, self.request()+"".join(PACKETS[int(q)] for q in self.bits)
                         + STOP + TAILS[self.mode]))

    def pad(self):
        return PADS[self.mode]

    def ticks(self):
        return len(self.head())+len(self.pad())

    def shift(self):
        return 2*len(self.pad())


def code(jobs, tail=()):
    """Work backwards through the program, with no access to the control."""
    data = bytes(tail)
    for job in reversed(jobs):
        if isinstance(job, (Query, signed.Adjust)):
            data = job.head()+route(job.pad(), data)
        else:
            data = bytes(int(pair, 2) for pair in job.code())+data
    return data


def stream(jobs, laps):
    """Prefix of the infinite supply, linear in laps for a fixed program."""
    if laps < 1:
        raise ValueError("expected at least one lap")
    body, lanes = b"", b""
    for job in reversed(jobs):
        if isinstance(job, (Query, signed.Adjust)):
            prefix, pad = routed(job.pad(), body)
            lanes = pad+lanes
            body = job.head()+prefix
        else:
            body = code([job], body)
    if not body:
        raise ValueError("an infinite loop requires a nonempty program body")
    out = bytearray(body)
    for _ in range(1, laps):
        body, lanes = routed(lanes, body)
        out.extend(body)
    return bytes(out)


def checkpoints(jobs, start):
    t, j = 0, start
    yield t, j
    for job in jobs:
        duration = job.ticks()
        t += duration
        j += (job.shift() if isinstance(job, (Query, signed.Adjust)) else 0)-duration
        yield t, j


def install(jobs, control, *, stationary=False, laps=None):
    if control not in (0, 1):
        raise ValueError("control must be one bit")
    jobs = tuple(jobs)
    if laps is not None and stationary:
        raise ValueError("the stationary detector requires a finite installation")
    j, tail, target = 0, (), None
    if stationary:
        from research.general.lamp_stop import borrow_dock as dock
        time, last = list(checkpoints(jobs, 0))[-1]
        d = time+1
        j = dock.port(d)-last
        # The adapter is one extra temporal digit. Each shift of two
        # sites reduces the number of temporal digits fitted by one.
        tail, target = dock.post(d, 1), dock.date(d)
    data = code(jobs, tail) if laps is None else stream(jobs, laps)
    if laps is not None:
        jobs *= laps
    strip = borrow.fit(f"{d:02b}" for d in data)
    core = strip+f"0{int(control)}"
    if stationary:
        drift = last+time
        if j-len(strip) != dock.origin(d)-2*d:
            raise AssertionError("unaligned chain")
        row = dock.assemble(d, core+"0"*drift)
    else:
        row = Row(core, j-len(strip))
    return row, tuple(checkpoints(jobs, j)), target


@dataclass(frozen=True)
class Trace:
    engine: str
    positions: tuple[tuple[int, int], ...]
    control: str
    words: tuple[tuple[str, str, str], ...]
    flags: tuple[str, ...]
    date: int | None
    matches: tuple[int, ...]
    signed_words: tuple[signed.Reading, ...]


def replay(jobs, control=1, *, stationary=False, flip=None, laps=None, backend="auto"):
    """Flip just the outgoing bit *after* sampling the given checkpoint."""
    jobs = tuple(jobs)
    row, positions, date = install(jobs, control, stationary=stationary, laps=laps)
    if laps is not None:
        jobs *= laps
    ports = [(t, j+1, 1) for t, j in positions]
    edit = None
    if flip is not None:
        if flip not in range(len(ports)):
            raise ValueError("unknown checkpoint")
        edit = ports[flip][:2]
    windows, words, flags, adjusted = set(ports), [], [], []
    for (tick, j), job in zip(positions, jobs):
        if isinstance(job, signed.Adjust):
            adjusted.append(tuple(job.probes(tick, j)))
            for probes in adjusted[-1]:
                windows.update(probes)
            continue
        if not isinstance(job, Query):
            continue

        def point(i, dt, dx):
            return tick+20+10*i+dt, j-20-10*i+dx, 1

        data = [[point(i, dt, dx) for i in range(len(job.bits))]
                for dt, dx in ((2, 1), (6, 5), (11, 6))]
        ends = [point(len(job.bits), dt, dx) for dt, dx in ((2, 1), (11, 4), (13, 4))]
        words.append(data)
        flags.append(ends)
        for probes in [*data, ends]:
            windows.update(probes)
    marks = []
    if stationary:
        from research.general.lamp_stop import borrow_dock as dock
        marks = [(t, dock.SITE, len(dock.MARKER)) for t in range(date+4)]
        windows.update(marks)
    windows = sorted(windows)
    engine, values = sample(row, windows, backend, flip=edit)
    cells = dict(zip(windows, values, strict=True))

    def read(probes, negate=False):
        return "".join(str(int(cells[p]) ^ negate) for p in probes)

    return Trace(engine, positions, read(ports),
                 tuple(tuple(read(probes, k == 2) for k, probes in enumerate(data))
                       for data in words), tuple(map(read, flags)), date,
                 tuple(t for t, i, n in marks if cells[t, i, n] == dock.MARKER),
                 tuple(signed.read(group, cells) for group in adjusted))


def parse(text):
    if "=" in text:
        name, bits = text.split("=", 1)
        if name == "two":
            return Query(bits)
        if name in ("zero", "one"):
            return Query(bits, 0 if name == "zero" else 2, ("clear", "both"))
        if name == "adjust":
            return signed.Adjust(bits)
        if "," in name:
            low, high, gate = map(int, name.split(","))
            return signed.Adjust(bits, gate, low, high)
        raise ValueError("expected zero=, one=, two=, adjust= or low,high,gate=")
    if ":" in text:
        k, q = text.split(":", 1)
        return scalar.Op(int(k), int(q))
    return scalar.Sub(binary(text))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("job", nargs="+", type=parse)
    parser.add_argument("--control", type=int, choices=(0, 1), default=1)
    parser.add_argument("--stationary", action="store_true")
    parser.add_argument("--flip", type=int)
    parser.add_argument("--laps", type=int, help="sample this many laps of a repeating program")
    opt = parser.parse_args()
    print(replay(opt.job, opt.control, stationary=opt.stationary, flip=opt.flip, laps=opt.laps))
