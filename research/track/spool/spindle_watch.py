"""A generated Forward arrival steers the last turn of a resident X register."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.track.spool import spindle as s
from research.track.spool import spindle_burst as b
from research.track.spool import spindle_duet as duet
from research.track.spool import spindle_reel as reel
from research.track.spool import spindle_thread as thread

LOAD = (0x304877A9A, 0x304877A02)


class Trace(NamedTuple):
    drive: list
    marker: str
    visits: list
    gates: list
    arrival: list
    rows: list


def turns(k):
    return 13*k+16


def length(k):
    return 4*k+3


def ticks(k):
    return 6+96*(turns(k)+1)


def width(k):
    return 34+549+456*(length(k)+1)


def pad(k):
    return (2*ticks(k)+38)//39


def pos(payload, n, k, i):
    return b.origin(payload, n, i)+39*(len(payload)+1+pad(k))*(i+1)


@lru_cache(maxsize=24)
def contact(a, k):
    """West edge of the resident block. No drive or gate data enter this calculation."""
    x = LOAD[a]
    u = v = 0
    for t in range(ticks(k)):
        u |= (x & 1) << t
        v |= ((x >> 1) & 1) << t
        # The terminal eighteen ticks need neither the arriving bit nor its far side.
        if t < ticks(k)-18:
            x |= ((thread.CLOCK >> (2*(t % 12))) & 3) << 34
        x = (x ^ ((x >> 1) | (x >> 2))) & ((1 << 34)-1)
    return u, v


@lru_cache(maxsize=128)
def prepare(a, k, payload, n, i):
    program = list(b.parts(payload, n, i))
    for c, emit, keep in reel.echo(payload, n, i, reel.open_mask):
        program.extend(reel.operation(c, not i % (1 << n), emit, keep))
    target = b.compile_parts(tuple(program))
    return "".join(thread._inverse(target[::-1], *contact(a, k), ticks(k)))[::-1]


def commands(drive, k, resident=None, gates=None):
    if not binary(drive) or k < 0:
        raise ValueError("use a nonempty binary input and nonnegative depth")
    count = len(drive)
    if resident is None:
        resident = str(k % 2)*count
    if len(binary(resident)) != count:
        raise ValueError("one resident bit per drive letter")
    if gates is None:
        gates = ["2"*length(k)]*count
    if len(gates) != count or any(len(seq) != length(k) or set(seq)-set("0123") for seq in gates):
        raise ValueError("one string of 4k+3 commands per drive letter")
    return resident, gates


def layout(drive, payload, k=0, *, resident=None, gates=None):
    """A finite row with independent lane data, gate slots and literal X inputs."""
    binary(payload)
    resident, gates = commands(drive, k, resident, gates)
    n, stock = s.depth(len(drive)), []
    pilots = (1 << (n-1))+1
    side = pos(payload, n, k, 0)
    for i in range(len(drive)+pilots):
        if i < len(drive):
            x, a, ops = drive[i], int(resident[i]), gates[i]
        else:
            x, a, ops = "0", k % 2, "2"*length(k)
        west = prepare(a, k, payload, n, i)
        body = west+f"{LOAD[a]:034b}"[::-1]+thread.panel(tuple(map(int, ops)))
        stock.append(body.rjust(side, "0")+duet.byte(x))
    return Row("".join(stock), width(k))


def probes(payload, n, k, count):
    def at(t, delta, size):
        return [(t, t+pos(payload, n, k, i)+delta, size) for i in range(count)]
    u = width(k)
    yield "drive", at(0, u, 8)
    yield "marker", at(41, u-60, 1)
    for j in range(turns(k)+1):
        yield "visit", at(6+96*j, 0, 8)
    for j in range(length(k)+1):
        yield "gate", at(60+312*(j+1), u-549-456*j, 4)
    yield "arrival", at(ticks(k)-18, 34, 4)


def replay(drive, payload, k=0, backend="auto", *, resident=None, gates=None, edit=None):
    n, count = s.depth(len(drive)), len(drive)
    row = layout(drive, payload, k, resident=resident, gates=gates)
    if edit is not None and not 0 <= edit < count:
        raise ValueError("edit a real drive lane")
    flip = None if edit is None else (41, 41+pos(payload, n, k, edit)+width(k)-60)
    ordered = sorted(probes(payload, n, k, count), key=lambda pair: pair[1][0][0])
    windows = [window for _, group in ordered for window in group]
    pitch = b.span(payload, n)+8+39*(len(payload)+1)
    for t, j, size in reel.windows(payload, n, count, len(payload)+1):
        i = (j-t)//pitch
        windows.append((t+ticks(k), j+ticks(k)+39*pad(k)*(i+1), size))
    engine, raw = sample(row, windows, backend, flip=flip)
    stages = {key: [] for key, _ in ordered}
    for r, (key, _) in enumerate(ordered):
        stages[key].append(raw[r*count:(r+1)*count])
    start = len(ordered)*count
    rows = [raw[r:r+count+1] for r in range(start, len(raw), count+1)]
    return engine, Trace(stages["drive"][0], "".join(stages["marker"][0]), stages["visit"],
                         stages["gate"], stages["arrival"][0], rows)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("drive", help="initial independent X letters")
    parser.add_argument("payload", help="binary program of rule 5")
    parser.add_argument("--depth", type=int, default=0)
    parser.add_argument("--resident", help="one initial resident bit per real lane")
    parser.add_argument("--gates", nargs="+", help="one string over 0123 per lane")
    parser.add_argument("--edit", type=int, help="flip this lane's generated tick-41 Z marker")
    opts = parser.parse_args()
    k = opts.depth
    engine, trace = replay(opts.drive, opts.payload, k, resident=opts.resident,
                           gates=opts.gates, edit=opts.edit)
    print(engine, "Z markers before edit", trace.marker)
    for j, group in enumerate(trace.visits):
        print(6+96*j, "resident", "".join(word[6] for word in group))
    print(ticks(k)-18, "arrival", "".join(word[0] for word in trace.arrival))
    for i, (phase, word) in enumerate(reel.epochs(opts.payload, s.depth(len(opts.drive)), trace.rows)):
        print(i, "Y" if i % 2 else "X", "phase", phase, word)
