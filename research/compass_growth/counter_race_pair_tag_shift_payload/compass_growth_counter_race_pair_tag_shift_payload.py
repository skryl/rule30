"""Carry freshly generated cyclic-tag bits between two stationary ports.

The receiver sees only three binary streams. Input installation uses
a finite right-edge map to choose ignored filler positions. The source
checker sees the observer's reports after the physical run is over.
"""

import argparse
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import block, raw, tape
from research.compass_growth.counter_race_pair_tag_shift_column.compass_growth_counter_race_pair_tag_shift_column import EMPTY
from research.compass_growth.counter_race_pair_tag_shift_column_nine.compass_growth_counter_race_pair_tag_shift_column_nine import direct
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary, compile_trace


A = "100000"
B = "101000"
C = {"0": "000010", "1": "000001"}
PROGRAM = Program((A, A, "", "", A+A, B+A, "", A, "", "", "", ""))


@dataclass(frozen=True)
class Layout:
    n: int
    payload: str

    def __post_init__(self):
        if self.n < 0 or not binary(self.payload) or 2*len(self.payload) > block(self.n):
            raise ValueError("expected n >= 0 and 1..floor(block(n)/2) message bits")

    @property
    def count(self):
        return block(self.n)-len(self.payload)

    @property
    def gap(self):
        return 22*self.count

    @property
    def span(self):
        return 22*(len(self.payload)-1)+3

    @property
    def port(self):
        return 44*block(self.n)+256+self.span

    @property
    def far(self):
        return self.port+self.gap

    @property
    def stop(self):
        return self.gap+22*block(self.n)

    def word(self, marked):
        active = "".join(C[x]+A for x in self.payload)
        return active+(A+A)*(self.count-len(self.payload))+("0" if marked else "")


def propagates(stream, delay):
    """Check the finite equality at all used samples.

    Bit i of z represents the site i cells west of the moving edge.
    After delay+t shifts, bit t is at the receiving port.
    """
    if delay < 0 or not binary(stream):
        raise ValueError("expected a nonnegative delay and a nonempty strip")
    z = int(compile_trace(stream).data, 2)
    mask = (1 << len(stream))-1
    for _ in range(delay):
        z = (z ^ ((z << 1) | (z << 2))) & mask
    for t, bit in enumerate(stream):
        if t % 11 in (0, 2) or t % 22 == 1:
            if (z >> t) & 1 != int(bit):
                return False
        z = (z ^ ((z << 1) | (z << 2))) & mask
    return True


@lru_cache(maxsize=256)
def fill(prefix, delay, last):
    """Choose a gap using earlier samples, before the next bit is supplied."""
    free = [i for i in range(19) if i not in (8, 10)]
    for weight in range(len(free)+1):
        for ones in combinations(free, weight):
            gap = "".join("1" if j in ones else "0" for j in range(19))
            if all(propagates(prefix+gap+"1"+x+str(int(last)), delay) for x in "01"):
                return gap
    raise ValueError("this size did not admit a local fill for both continuations")


def strip(layout):
    """Only samples 0,1,2,11 and 13 of each 22-tick pair are constrained."""
    result = ""
    for i, x in enumerate(layout.payload):
        last = i+1 == len(layout.payload)
        if i:
            if layout.n == 0 and len(layout.payload) == 2:
                result += "0110000000000100100"  # one common fill for all four words
            else:
                result += fill(result, layout.gap, last)
        result += "1"+x+str(int(last))
    if not propagates(result, layout.gap):
        raise ValueError("the sampled return check failed for this size")
    return result


@lru_cache(maxsize=24)
def base(n, length, marked):
    """Prepare the clock independently of the actual bits."""
    z = raw(tape(n, n if marked else None))
    age = 92+22*length
    start = z.start-156-143*((22*length+142)//143)
    end = 44*block(n)+257
    _, (cells,) = sample(z, [(age, start, end-start)], "python")
    return Row(cells, start, z.left)


def encode(layout, marked):
    z = base(layout.n, len(layout.payload), marked)
    patch = compile_trace(strip(layout)).data
    return Row(z.data+patch, z.start, z.left)


def observe(streams):
    """No size, phase counter, program, queue or external clock."""
    clock = left = right = spare = ""
    shut_left = shut_right = False
    for a, u, v in zip(*streams, strict=True):
        clock, left, right = (clock+a)[-9:], (left+u)[-9:], (right+v)[-9:]
        token = direct(clock)
        if token == EMPTY:
            yield ""
            return
        if token.gate == 1:
            if not shut_left and left[0] == "1":
                spare = C[left[1]]
            else:
                bit = right[1] if not shut_right and right[0] == "1" else "0"
                spare = "10"+bit+"000" if token.head == "1" else "010"+bit+"00"
            shut_left |= left[2] == "1"
            shut_right |= right[2] == "1"
        yield spare[:1] or None
        spare = spare[1:]


def measure(layout, marked, end, backend, flip=None):
    ports = (8, layout.port, layout.far)
    windows = ((t, p, 1) for t in range(end+1) for p in ports)
    _, data = sample(encode(layout, marked), windows, backend, flip=flip)
    # orbits.sample applies flips after recording their own tick.
    if flip and flip[1] in ports:
        i = 3*flip[0]+ports.index(flip[1])
        data[i] = str(1-int(data[i]))
    return tuple("".join(data[i::3]) for i in range(3))


class Trial(NamedTuple):
    streams: tuple
    reports: tuple
    items: tuple
    alarms: tuple


def verify(layout, marked, reports):
    """Use the ordinary FIFO to check every report and the item it came from."""
    queue = deque((x, (-1, i)) for i, x in enumerate(layout.word(marked)))
    items = []
    for t, report in enumerate(reports):
        i = len(items)
        if t != 8+11*(i//6)+i % 6:
            if report is not None:
                raise AssertionError(("off clock", t, report))
            continue
        if not queue:
            if report != "" or marked:
                raise AssertionError(("empty", t, report))
            break
        x, origin = queue.popleft()
        if x != report:
            raise AssertionError(("head", t, i, report, x))
        items.append((t, x, origin))
        app = PROGRAM.rules[i % 12] if x == "1" else ""
        queue.extend((b, (i, k)) for k, b in enumerate(app))
    for j, x in enumerate(layout.payload):
        put = 12*j+4+int(x)
        get = 12*(layout.count+j)+2+int(marked)
        if items[get][1:] != (x, (put, 2)):
            raise AssertionError(("generated item", j, items[get], put))
    return tuple(items)


def replay(n, payload, marked=False, *, laps=12, backend="auto"):
    layout = Layout(n, payload)
    if laps < 0:
        raise ValueError("negative continuation length")
    streams = measure(layout, marked, layout.stop+11+11*laps, backend)
    reports = tuple(observe(streams))
    alarms = tuple(streams[0].find(p)+len(p)-1 if p in streams[0] else None
                   for p in ("10100101", "1111"))
    if alarms != ((None, None) if marked else (layout.stop+8, layout.stop+11)):
        raise AssertionError(("alarm", alarms))
    return Trial(streams, reports, verify(layout, marked, reports), alarms)


class Change(NamedTuple):
    edit: tuple
    arrival: int
    report: int
    old: str
    new: str


def interrupt(n, payload, j, marked=False, *, distance=None, backend="auto"):
    """Intervene once in transit and compare through the end of that group."""
    layout = Layout(n, payload)
    d = layout.gap//2+8 if distance is None else distance
    if not 0 <= j < len(payload) or not layout.gap+16 <= 2*d <= 2*layout.gap:
        raise ValueError("expected a valid bit index and a late intervention")
    edge = layout.gap+22*j
    flip = (22*j+1+d, layout.port+d)
    end = edge+13
    target = edge+10+int(marked)
    clean = measure(layout, marked, end, backend)
    changed = measure(layout, marked, end, backend, flip)
    if (clean[0] != changed[0] or clean[1] != changed[1] or
            clean[2][:edge+1] != changed[2][:edge+1] or
            clean[2][edge+1] == changed[2][edge+1]):
        raise AssertionError("unexpected first discrepancy")
    before, after = tuple(observe(clean)), tuple(observe(changed))
    if ([i for i, (a, b) in enumerate(zip(before, after, strict=True)) if a != b] != [target]
            or before[target] != payload[j] or after[target] != str(1-int(payload[j]))):
        raise AssertionError("unexpected changed command")
    return Change(flip, edge+1, target, before[target], after[target])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("payload")
    cli.add_argument("--n", type=int, default=0)
    cli.add_argument("--marked", action="store_true")
    cli.add_argument("--interrupt", type=int)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    layout = Layout(args.n, args.payload)
    trial = replay(args.n, args.payload, args.marked, backend=args.backend)
    print("stations", 8, layout.port, layout.far, "delay", layout.gap)
    print("reports", len(trial.items), "alarms", trial.alarms)
    for j in range(len(args.payload)):
        i = 12*(layout.count+j)+2+int(args.marked)
        print("generated command", i, "report tick, value, source", trial.items[i])
    if args.interrupt is not None:
        print(interrupt(args.n, args.payload, args.interrupt, args.marked, backend=args.backend))
