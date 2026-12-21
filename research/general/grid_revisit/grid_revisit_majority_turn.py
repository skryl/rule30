"""A generated sign command and a moving two-bit Rule 30 register.

Use a flag directly or obtain it from an oscillator and a serial program.
The direct input can also start the perpetual motion on periodic stock.
All physical readings use the packed orbit runner.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_majority_nand as nand
from research.general.grid_revisit import grid_revisit_majority_store as store
from research.general.grid_revisit.grid_revisit_majority_word import Word
from research.general.lamp_stop import borrow, borrow_dock as dock, borrow_script as script
from research.general.orbits.orbits import ports, sample
from research.general.rule30.rule30 import Row, binary

BASE = 0x2541A3FF
LOW = 0x2250D0
HIGH = 0x212C
ADVANCE = nand.pulses("32232130000")
EXIT = nand.pulses("32202320103")
TRANSIENT = 2695
PERIOD = 23785


def mask(operand):
    if operand not in range(4):
        raise ValueError("operand must be in 0..3")
    return BASE ^ (LOW if operand & 1 else 0) ^ (HIGH if operand & 2 else 0)


def field(width, bits):
    for _ in range(width):
        yield f"{bits & 3:02b}"
        bits = (bits >> 2) ^ (bits | bits >> 1)


def prefix(operand):
    return tuple(field(15, mask(operand)))+("11",)*6


def repeat(count, tail):
    """Compile the same transported clock repeatedly using two bit planes."""
    if count < 0:
        raise ValueError("negative number of increments")
    x, y = (int("".join(q[i] for q in reversed(ADVANCE)), 2) for i in (0, 1))
    u, v = (int("".join(q[i] for q in reversed(tail)) or "0", 2) for i in (0, 1))
    n = len(tail)
    for _ in range(count):
        a, b = (u << 2) | 3, (v << 2) | 3
        for _ in range(2):
            b = (b >> 1) ^ (a | b)
            a = (a >> 1) ^ (a | b)
        bits = (1 << n)-1
        u, v = x | ((a & bits) << 11), y | ((b & bits) << 11)
        n += 11
    if n == 0:
        return ()
    return tuple(a+b for a, b in zip(f"{u:0{n}b}"[::-1], f"{v:0{n}b}"[::-1], strict=True))


def route(operand, count, tail):
    out = EXIT+nand.recover(tuple(field(4, 36))+tail, 4)
    return prefix(operand)+repeat(count, out)


@lru_cache(maxsize=1)
def stock():
    """Reconstruct a finite prefix of the fixed tape and its spatial period."""
    n = TRANSIENT+PERIOD+68
    bits = borrow.fit(prefix(0)+repeat((n+21)//22, ()))[::-1]
    if bits[TRANSIENT:-PERIOD] != bits[TRANSIENT+PERIOD:]:
        raise AssertionError("period mismatch")
    return bits[:TRANSIENT], bits[TRANSIENT:TRANSIENT+PERIOD]


def perpetual(operand, flag, appointment=0):
    if flag not in (0, 1) or appointment < 0:
        raise ValueError("expected one bit and a nonnegative appointment")
    west, period = stock()
    plate = f"{mask(operand):030b}"
    return Row(west[30:][::-1]+plate+f"0{flag}", 20+9*appointment-TRANSIENT, period)


def verify_stock(backend="auto"):
    """Compare the returning prefix through one full additional west period."""
    store.require_runner(backend)
    n = TRANSIENT+PERIOD+68
    engine, (u, v) = sample(perpetual(0, 0), [(21, -1-n, n), (34, -10-n, n)], backend)
    if u != v:
        raise AssertionError("western half-line did not return")
    return engine


@dataclass(frozen=True)
class Motion:
    engine: str
    command: int
    activated: str
    scheduled: tuple[int, ...]
    data: tuple[str, ...]
    site_zero: str


def motion(operand, flag, count, *, flip=None, backend="auto"):
    """Move past site zero at tick 21+13*count, on literal periodic tails.

    A diagnostic changes just the generated input at tick 15 ('choice')
    or the stationary high reading at tick 28+13*j (integer j).
    """
    store.require_runner(backend)
    row = perpetual(operand, flag, count)
    start = 20+9*count
    trigger = (15, start-15, 6)
    late = 21+13*count
    if flip is None:
        edit = None
    elif flip == "choice":
        edit = (15, start-11)
    elif isinstance(flip, int) and 0 <= flip <= count:
        edit = (28+13*flip, 9*(count-flip))
    else:
        raise ValueError("expected choice or a visited register step")
    idx = set(range(min(5, count+1))) | {count, count+1, count+2}
    if isinstance(flip, int):
        idx.update((flip, flip+1))
    steps = tuple(sorted(idx))
    probes = [(21+13*j, start-21-9*j, 7) for j in steps]
    stationary = [(late+j, 0, 1) for j in range(11)]
    windows = sorted([trigger]+probes+stationary)
    engine, values = sample(row, windows, backend, flip=edit)
    seen = dict(zip(windows, values, strict=True))
    return Motion(engine, int(seen[trigger][4]), seen[trigger], steps,
                  tuple(seen[w] for w in probes), "".join(seen[w] for w in stationary))


@dataclass(frozen=True)
class Board:
    row: Row
    start: int
    site: int
    deadline: int


def build(bits, operand, count, *, program=None, weights=None, word="", prior=(),
          final=(), r=0, alarm=False):
    if count < 0 or r < 0:
        raise ValueError("negative count or padding")
    if weights is not None and program is not None:
        raise ValueError("choose only one launcher")
    binary(bits)
    direct = program is None and weights is None
    if direct:
        if len(bits) != 1 or r or word or prior:
            raise ValueError("supply one direct bit or use a processor")
        s = 0
    else:
        t = (1543+360*len(weights)+768*sum(weights) if program is None
             else store.counter.date(len(program)))
        s = t+3+2*r+2*len(binary(word))+len(script.code(prior))
    d = s+37+13*count+len(script.code(final))
    p = dock.origin(d)-s-8-4*count if alarm else 0
    image = route(0 if direct else operand, count, script.code(final)+nand.terminal(d, alarm))
    if direct:
        west = borrow.fit(image)
        raw = Row(west+"00", p-len(west))
        pins = (p+1,)
    else:
        jobs = (Word(word), *prior, nand.Supply(image))
        if program is not None:
            v = store.signed.layout(program, 2*r+1, jobs)
        else:
            v = store.shift.install(tuple(weights), 2*r+1, jobs)
        if len(v.pins) != len(bits) or v.start != t:
            raise ValueError("incorrect processor inputs")
        z = p+s-t-v.origin-2
        raw = Row(v.template.data, v.template.start+z)
        pins = tuple(i+z for i in v.pins)
    if alarm:
        if raw.start != dock.origin(d)-2*d:
            raise AssertionError("detector misaligned")
        raw = dock.assemble(d, raw.data.ljust(2*d, "0"))
    # Complete the inverse before loading any processor input or direct flag.
    cells = bytearray(raw.data, "ascii")
    if direct:
        cells[p-30-raw.start:p-raw.start] = f"{mask(operand):030b}".encode("ascii")
    for pin, bit in zip(pins, bits, strict=True):
        cells[pin-raw.start] = ord(bit)
    return Board(Row(cells.decode("ascii"), raw.start, raw.left, raw.right), s, p, d)


@dataclass(frozen=True)
class Trace:
    engine: str
    incoming: int
    activation: str
    release: str
    after: str
    high: int
    output: int
    alarm: int | None
    expected: int | None


def replay(bits, operand, count, *, final=(), alarm=True, flip=False, backend="auto", **kwargs):
    store.require_runner(backend)
    h = build(bits, operand, count, alarm=alarm, final=final, **kwargs)
    t, p = h.start, h.site
    end = p-28-9*count
    windows = [(t, p+1, 1), (t+15, p-15, 6), (t+21, p-21, 7),
               (t+21+13*count, p-21-9*count, 7), (t+36+13*count, end+1, 1),
               (h.deadline-1, end+1-len(script.code(final)), 1)]
    edit = (t+15, p-11) if flip else None
    engine, values = sample(h.row, windows, backend, flip=edit)
    date = first = None
    if alarm:
        date = dock.date(h.deadline)
        _, match = ports(h.row, dock.MARKER, date+1, 1, backend, flip=edit, site=dock.SITE)
        first = match[0] if match else None
    a, b, c, d, e, f = values
    return Trace(engine, int(a), b, c, d, int(e), int(f), first, date)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("bits")
    ap.add_argument("operand", type=int)
    ap.add_argument("count", type=int)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--program")
    mode.add_argument("--weights", type=int, nargs="+")
    mode.add_argument("--perpetual", action="store_true")
    ap.add_argument("--flip", action="store_true")
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--word", default="")
    ap.add_argument("--prior", type=script.parse, nargs="*", default=())
    ap.add_argument("--final", type=script.parse, nargs="*", default=())
    ap.add_argument("--no-alarm", action="store_false", dest="alarm")
    args = vars(ap.parse_args())
    if args.pop("perpetual"):
        if args["word"] or args["prior"] or args["final"] or len(binary(args["bits"])) != 1:
            ap.error("perpetual motion uses one flag without a script")
        print("stock", verify_stock(args["backend"]))
        print(motion(args["operand"], int(args["bits"]), args["count"],
                     flip="choice" if args["flip"] else None, backend=args["backend"]))
    else:
        print(replay(**args))


if __name__ == "__main__":
    main()
