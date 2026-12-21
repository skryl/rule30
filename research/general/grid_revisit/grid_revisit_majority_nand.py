"""A reusable 90-cell interval for a two-input NAND in Rule 30.

Use two raw pins, or a signed/weighted oscillator followed by any
finite chain of transfers. Each transfer advances 88 rays and ends
with an arbitrary new western input. The all-time alarm is optional.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_majority_split as split
from research.general.grid_revisit import grid_revisit_majority_store as store
from research.general.grid_revisit.grid_revisit_majority_word import Word
from research.general.lamp_stop import borrow, borrow_dock as dock, borrow_script as script
from research.general.orbits.orbits import ports, sample
from research.general.rule30.rule30 import Row, binary

DRIVE = ("00012033311331101203202022303021032230212103310130232"
         "10233213300103122331203033003222333232101130132210302")
FRONT = "30033303303000000033033300330303303030333030"
PLATES = (0x2BB42493, 0x2BB52493)
PERIOD = ("00", "00", "00", "11")*4
HOLD = PERIOD*8


def pulses(digits):
    return tuple(f"{int(d):02b}"[::-1] for d in digits)


def recover(tape, n):
    """Move n pairs westward, inverting one diagonal at a time."""
    if not 0 <= n <= len(tape):
        raise ValueError("incorrect recovered length")
    if len(tape) == n:
        return ()
    a, b = (int("".join(q[i] for q in reversed(tape)), 2) for i in (0, 1))
    for _ in range(n):
        b = (b >> 1) ^ (a | b)
        a = (a >> 1) ^ (a | b)
    width = len(tape)-n
    mask = (1 << width)-1
    x, y = (f"{z & mask:0{width}b}"[::-1] for z in (a, b))
    return tuple(p+q for p, q in zip(x, y, strict=True))


def capture(tape):
    return pulses(DRIVE)+recover(pulses(FRONT)+tape, 44)


def field(u):
    p = PLATES[u]
    for _ in range(15):
        yield f"{p & 3:02b}"
        p = (p >> 2) ^ (p | (p >> 1))


@dataclass(frozen=True)
class Stage:
    command: int
    jobs: tuple = ()

    def __post_init__(self):
        if self.command not in range(16):
            raise ValueError("expected a four-bit function")

    def attach(self, tape):
        head = script.code(self.jobs+split.ANCHOR+split.WRITES[self.command])
        return head+("11",)+HOLD+capture(tape)

    def ticks(self):
        return sum(q.ticks() for q in self.jobs)


@dataclass(frozen=True)
class Supply:
    digits: tuple[str, ...]

    def code(self):
        return self.digits


@dataclass(frozen=True)
class Board:
    base: store.shift.Board
    last: int
    first: int
    deadline: int | None

    def row(self, bits):
        if len(binary(bits)) != len(self.base.pins):
            raise ValueError("one bit per input required")
        return self.base.row(int(bits[::-1], 2))


def terminal(d, alarm):
    if not alarm:
        return ()
    return (f"{dock.post(d, 1)[0]:02b}",)


@lru_cache(maxsize=8)
def direct(wait, alarm=True):
    """Literal g at p+1 and u at p-17. All other initial sites are fixed."""
    if wait < 0:
        raise ValueError("negative delay")
    d = 297+16*wait
    p = dock.origin(d)-88 if alarm else 0
    supply = tuple(field(0))+pulses("303")+HOLD+PERIOD*wait+capture(terminal(d, alarm))
    west = borrow.fit(supply)
    row = Row(west+"00", p-len(west))
    if alarm:
        if row.start != dock.origin(d)-2*d:
            raise AssertionError("incorrect detector placement")
        row = dock.assemble(d, row.data.ljust(2*d, "0"))
    if row[p+1] or row[p-17]:
        raise AssertionError("nonzero raw pin")
    x = store.shift.Board(row, (p+1, p-17), 0, p-2, 0, d if alarm else None)
    return Board(x, d-1, p, d if alarm else None)


@lru_cache(maxsize=8)
def layout(stages, word, final, r, program, weights, alarm):
    if r < 0:
        raise ValueError("negative padding")
    t = (1543+360*len(weights)+768*sum(weights) if program is None
         else store.counter.date(len(program)))
    s = t+3+2*r+2*len(binary(word))
    d = s+sum(468+op.ticks() for op in stages)+len(script.code(final))+1
    tape = script.code(final)+terminal(d, alarm)
    for op in reversed(stages):
        tape = op.attach(tape)
    jobs = (Word(word), Supply(tape))
    if program is None:
        v = store.shift.install(weights, 2*r+1, jobs)
    else:
        v = store.signed.layout(program, 2*r+1, jobs)
    if v.start != t:
        raise AssertionError("incorrect launch date")
    p = v.origin+2
    if alarm:
        z = dock.origin(d)-t-88*len(stages)-p
        if v.template.start+z != dock.origin(d)-2*d:
            raise AssertionError("incorrect detector placement")
        row = dock.assemble(d, v.template.data.ljust(2*d, "0"))
        v = store.shift.Board(row, tuple(j+z for j in v.pins), t, v.origin+z, v.radius, d)
        p += z
    return Board(v, d-1, p-(s-t), d if alarm else None)


@dataclass(frozen=True)
class Reading:
    tick: int
    site: int
    incoming: int
    profile: str
    computed: str
    result: str


@dataclass(frozen=True)
class Trace:
    engine: str
    pins: tuple[int, ...]
    stages: tuple[Reading, ...]
    operands: tuple[str, ...]
    output: int
    alarm: int | None
    expected: int | None


def replay(bits, *, stages=None, word="", final=(), r=0, wait=0, program=None,
           weights=(1,), alarm=True, flip=None, backend="auto"):
    """A diagnostic flip only toggles the stored upper operand after sampling.

    In direct mode, flip chooses one of the wait repetitions. In chain
    mode, it chooses one of the transfers at the end of its 318-tick prefix.
    The scheduled report is checked on every tick through one past its date.
    """
    store.require_runner(backend)
    if stages is None:
        if word or final or r or program is not None or tuple(weights) != (1,):
            raise ValueError("use stages for a processor launch")
        h = direct(wait, alarm)
    else:
        if wait:
            raise ValueError("wait is for the direct two-pin input")
        stages = tuple(stages)
        h = layout(stages, word, tuple(final), r, program, tuple(weights), alarm)
    row = h.row(bits)
    edit = None
    windows = []
    actions, operands = [], []
    p = h.first
    if stages is None:
        for j in range(wait):
            t = 152+16*j
            pair = ((t, p+1-t, 1), (t, p+89-t, 1))
            windows.extend(pair)
            operands.append(pair)
            if j == flip:
                edit = pair[1][:2]
        t = 146+16*wait
        actions.append(((0, p+1, 1), (t, p-t, 90),
                        (t+106, p-t-106+88, 2), (t+150, p-t-62, 2)))
        p -= t+62
    else:
        t = h.base.start+3+2*r+2*len(word)
        for j, op in enumerate(stages):
            t += op.ticks()
            p -= op.ticks()
            actions.append(((t, p+1, 1), (t+318, p-318, 90),
                            (t+424, p-424+88, 2), (t+468, p-380, 2)))
            if j == flip:
                edit = (t+318, p-318+89)
            t += 468
            p -= 380
        p -= len(script.code(final))
    if flip is not None and edit is None:
        raise ValueError("invalid edit index")
    for action in actions:
        windows.extend(action)
    output = (h.last, p+1, 1)
    windows.append(output)
    windows = sorted(set(windows))
    engine, values = sample(row, windows, backend, flip=edit)
    seen = dict(zip(windows, values, strict=True))
    rows = tuple(Reading(a[0], a[1], int(seen[a]), seen[b][1::88], seen[c], seen[d])
                 for a, b, c, d in actions)
    snapshots = tuple(seen[a]+seen[b] for a, b in operands)
    date = first = None
    if alarm:
        date = dock.date(h.deadline)
        _, match = ports(row, dock.MARKER, date+1, 1, backend, flip=edit, site=dock.SITE)
        first = match[0] if match else None
    return Trace(engine, h.base.pins, rows, snapshots, int(seen[output]), first, date)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bits")
    ap.add_argument("--stages", type=int, nargs="+", help="one opcode per NAND transfer")
    ap.add_argument("--word", default="")
    ap.add_argument("--final", type=script.parse, nargs="*", default=())
    ap.add_argument("--r", type=int, default=0)
    ap.add_argument("--wait", type=int, default=0)
    source = ap.add_mutually_exclusive_group()
    source.add_argument("--program")
    source.add_argument("--weights", type=int, nargs="+", default=[1])
    ap.add_argument("--flip", type=int)
    ap.add_argument("--no-alarm", action="store_false", dest="alarm")
    ap.add_argument("--backend", default="auto")
    args = ap.parse_args()
    if args.stages is not None:
        args.stages = tuple(map(Stage, args.stages))
    print(replay(**vars(args)))


if __name__ == "__main__":
    main()
