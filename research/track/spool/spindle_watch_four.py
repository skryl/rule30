"""Run a pair of mutually controlling Rule 30 signals or a two-bit program."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_burst as burst
from research.track.spool import spindle_duet as duet
from research.track.spool import spindle_thread as thread
from research.track.spool import spindle_watch as watch

WORDS = (0x600, 0x300, 0xB00, 0xC00)
ADAPTER = (18, 12, 0x2A44A)
CHIPS = (
    ("0132", 0x1295A6), ("0321", 0x7DE974), ("3021", 0x062E0F),
    ("3102", 0x103D84), ("1332", 0x37AC7C), ("2010", 0x1263A7),
    ("2120", 0x1129AA), ("2213", 0x589920), ("3011", 0x13F85B),
    ("0032", 0x393445), ("2133", 0x7CFC68),
)
OUTLETS = (0x3561, 0x9BE0, 0x37BD8, 0x345D9, 0xA116E, 0x968FA, 0xDF91, 0x1D98C,
           0x9782, 0xDF28, 0xAC0C8, 0xA9E3, 0x343055, 0x5667, 0xEA98, 0x55F5)
LATCH = ((23, 14, CHIPS[0][1]), (20, 11, 0xF4ABE))


class Trace(NamedTuple):
    pair: str
    ports: list
    probes: list
    output: str | None


@lru_cache(maxsize=1)
def compiler():
    """All 256 transformations. In table f, character q is the next state on q."""
    paths = {"0123": ()}
    for _ in range(3):
        new = {}
        for state, path in paths.items():
            for table, code in CHIPS:
                result = "".join(table[int(q)] for q in state)
                new.setdefault(result, path+((23, 14, code),))
        paths = new
    return paths


def program(ops, out):
    """Each operation is a four-digit string. Output bit q comes from mask bit q."""
    if not 0 <= out < 16:
        raise ValueError("the outlet needs a four-bit truth table")
    yield ADAPTER
    for table in ops:
        if table not in compiler():
            raise ValueError("each instruction is a string of four digits from 0 through 3")
        yield from compiler()[table]
    yield 22, 15, OUTLETS[out]


def ring(prefix, period, count):
    """First count cells of the Lean Ring.field, returned west to east.

    One register per instruction suffices for an ultimately periodic
    controller. Registers advance in lockstep east to west as the
    finite generator emits the initial stock one cell at a time.
    """
    if not period or count < 0:
        raise ValueError("use a nonempty period and nonnegative cell count")
    parts = (*prefix, *period)
    regs = [state for _, _, state in parts]
    out = []
    for _ in range(count):
        bits = [(r >> (w-1)) & 1 for r, (w, _, _) in zip(regs, parts)]
        out.append(str(bits[0]))
        bits.append(bits[len(prefix)])
        for i, (_, ticks, _) in enumerate(parts):
            z = regs[i] << 1
            for _ in range(ticks):
                z ^= (z >> 1) | (z >> 2)
            regs[i] = ((regs[i] << 1) | (bits[i+1] ^ (z & 1))) & ((1 << (2*ticks))-1)
    return "".join(reversed(out))


@lru_cache(maxsize=48)
def _west(resident, k, target):
    return "".join(thread._inverse(target[::-1], *watch.contact(resident, k), watch.ticks(k)))[::-1]


def layout(resident, drive, target, gates="222"):
    """Install the target stock after the Watch sweep without knowing its output."""
    if resident not in (0, 1) or drive not in (0, 1):
        raise ValueError("resident and drive must each be one bit")
    k = len(gates)//4
    watch.commands(str(int(drive)), k, gates=[gates])
    west = _west(resident, k, target)
    body = f"{watch.LOAD[resident]:034b}"[::-1]+thread.panel(tuple(map(int, gates)))
    return Row(west+body+duet.byte(drive), -len(west))


def replay(resident, drive, cycles=3, backend="auto", *, gates="222", edit=None, ops=None, out=6):
    """Trace the U,V loop, or execute finite operations followed by a literal X outlet.

    A diagnostic intervention toggles one interior cell after sampling it.
    The Latch theorem covers a U edit when C is high and a V edit when X
    is high. The simulator also allows edits outside that domain.
    """
    if cycles < 0 or (edit is not None and (ops is not None or not 0 <= edit < 2*cycles)):
        raise ValueError("select an existing loop half-turn for the intervention")
    if ops is None:
        target = ring((ADAPTER,), LATCH, 18+43*cycles)
    else:
        target = burst.compile_parts(tuple(program(ops, out)))
    row = layout(resident, drive, target, gates)
    t = watch.ticks(len(gates)//4)
    j = 0
    windows = [(t, t+j, 12)]
    t, j = t+12, j-18
    windows.append((t, t+j, 12))
    flip = None
    if ops is not None:
        for _ in ops:
            t, j = t+42, j-69
            windows.append((t, t+j, 12))
        windows.append((t+15, t+15+j-22, 8))
        engine, raw = sample(row, windows, backend)
        return engine, Trace(raw[0], raw[1:-1], [], raw[-1])
    for i in range(2*cycles):
        w, ticks, _ = LATCH[i % 2]
        t, j = t+ticks, j-w
        windows.append((t-2, t-2+j+12, 1))
        if edit == i:
            flip = windows[-1][:2]
        windows.append((t, t+j, 12))
    engine, raw = sample(row, windows, backend, flip=flip)
    return engine, Trace(raw[0], raw[1::2], raw[2::2], None)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("resident", type=int, choices=(0, 1))
    parser.add_argument("drive", type=int, choices=(0, 1))
    parser.add_argument("--gates", default="222", help="4k+3 Forward commands over 0123")
    parser.add_argument("--cycles", type=int, default=3, help="number of U,V periods")
    parser.add_argument("--edit", type=int, help="flip the probe in this zero-based half-turn")
    parser.add_argument("--ops", nargs="*", help="use finite four-digit tables instead of U,V")
    parser.add_argument("--out", type=int, default=6, help="truth table of the X outlet")
    args = vars(parser.parse_args())
    engine, trace = replay(**args)
    t = watch.ticks(len(args["gates"])//4)
    print(engine, "contact at", t, trace.pair)
    print("tick   aperture      X C  next  probe")
    t += 12
    for i, raw in enumerate(trace.ports):
        next_op = pin = ""
        if i < len(trace.probes):
            next_op = "UV"[i % 2]
            pin = trace.probes[i]+(" flipped" if args["edit"] == i else "")
        print(f"{t:6} {raw}  {raw[11]} {raw[8]}  {next_op:4}  {pin}")
        t += LATCH[i % 2][1] if args["ops"] is None else 42
    if trace.output is not None:
        print(t-42+15, "X outlet", trace.output)
