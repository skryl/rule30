"""A stationary empty signal one tick after the last generated pop.

The unmarked and marked orbits run without edits. Optionally admit a
one at an odd command by lowering both physical head copies. Scans
use one row each. The source comparison runs after the measurements.
"""

import argparse
from collections import deque
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import PROGRAM, block, encode, pulse, tape
from research.compass_growth.counter_race_pair_tag_shift_scan.compass_growth_counter_race_pair_tag_shift_scan import Reading, Window, boundary, decode
from research.general.orbits.orbits import sample


PATTERN = "000010011"


def observe(strip):
    """Read sites 3 through 14 inclusive, without a date or input."""
    if len(strip) != 12:
        raise ValueError("expected sites 3 through 14")
    return pulse(strip), str(1-int(strip[5])), strip[3:] == PATTERN


def incoming(row):
    """Command scan, distinguishing the two-copy admission at site 7."""
    r = decode(row)
    if pulse("".join(str(row[j]) for j in range(3, 8))) == 2 and row[7] and not row[8]:
        return Reading("10"+r.tape, r.pairs+1, r.east, r.west)
    return r


def outgoing(row):
    """Output scan. Sites 8 and 11 may each add an item group."""
    x = boundary(row, 12, 0)
    a = (x-8)//11+row[8]
    return Reading("0"*row[11]+"10"*a, a, x, None)


class Trace(NamedTuple):
    rows: tuple
    commands: dict
    outputs: dict
    consumed: tuple
    first: int | None


def verify(word, rows, inputs, outputs, changed):
    """Check raw timing and independently follow the ordinary FIFO."""
    queue = deque((v, (-1, j)) for j, v in enumerate(word))
    items = []
    for t, cells in enumerate(rows):
        gate, head, alarm = observe(cells)
        if gate != (t % 11+1 if t % 11 < 2 else 0):
            raise AssertionError(("clock", t, cells))
        if t == changed:
            queue.appendleft(("1", (-2, 0)))
        snap = inputs.get(t) or outputs.get(t)
        if snap is not None and snap.tape != "".join(v for v, _ in queue):
            raise AssertionError(("queue", t, snap.tape))
        if alarm != (not queue):
            raise AssertionError(("alarm", t, alarm, len(queue)))
        if alarm:
            return tuple(items), t
        if gate:
            value, origin = queue.popleft()
            if head != value or (gate == 2 and cells[7] == value):
                raise AssertionError(("read", t, value, cells))
            app = PROGRAM.rules[len(items) % 4] if value == "1" else ""
            items.append((t, value, origin))
            queue.extend((v, (t, i)) for i, v in enumerate(app))
    return tuple(items), None


def replay(n, marker=None, *, admit=None, laps=20, backend="auto"):
    word = tape(n, marker)
    b = block(n)
    if laps < 0:
        raise ValueError("expected nonnegative observation length")
    if admit is not None and (marker is not None or not 0 <= admit < 4*b):
        raise ValueError("admission requires an unmarked pair index in 0..4b-1")
    stop = 44*b-9
    changed = None if admit is None else 11*admit+1
    edits = () if changed is None else ((changed, 8), (changed, 10))
    # Dates size the sampled cone and select scans in their proved domains.
    # Neither the stationary detector nor a scan takes these parameters.
    end = stop if marker is None and changed is None else stop+11*laps
    last_scan = stop if changed is None else changed+1
    if marker is not None:
        last_scan = 22*block(marker)+1
    reach = 44*b+32
    windows = [(t, -reach, 2*reach+1) if t <= last_scan and t % 11 < 3
               else (t, 3, 12) for t in range(end+1)]
    _, data = sample(encode(word), windows, backend, flips=edits)
    rows, inputs, outputs = [], {}, {}
    for (t, start, _), raw in zip(windows, data):
        z = Window(start, raw)
        if t == changed:
            # orbits.sample applies changes after sampling the specified row.
            z = z.flip(8).flip(10)
        strip = z.data[3-start:15-start]
        rows.append(strip)
        if t <= last_scan:
            if observe(strip)[0]:
                inputs[t] = incoming(z)
            elif t % 11 == 2 and marker is None:
                outputs[t] = outgoing(z)
    items, first = verify(word, rows, inputs, outputs, changed)
    expected = stop if marker is None and changed is None else None
    if first != expected:
        raise AssertionError(("first", expected, first))
    return Trace(tuple(rows), inputs, outputs, items, first)


def veto(n, backend="auto"):
    """A separate one-copy experiment covers just the immediate alarm."""
    t = 44*block(n)-10
    _, rows = sample(encode(tape(n)), [(t, 3, 12), (t+1, 3, 12)],
                     backend, flips=((t, 10),))
    if rows[0][7] != "1" or rows[1][8] != "1" or observe(rows[1])[2]:
        raise AssertionError(("single-site veto", t, rows))
    return rows[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--marker", type=int)
    parser.add_argument("--admit", type=int)
    parser.add_argument("--laps", type=int, default=20)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    trial = replay(args.n, args.marker, admit=args.admit, laps=args.laps, backend=args.backend)
    print("commands", len(trial.consumed), "first alarm", trial.first,
          "through", len(trial.rows)-1)
    print("last four reads with origins", trial.consumed[-4:])
    if trial.outputs:
        t = max(trial.outputs)
        print("input ", t-1, trial.rows[t-1], trial.commands[t-1].tape)
        print("output", t, trial.rows[t], trial.outputs[t].tape or "empty")
    if trial.first is not None:
        print("single-site veto", veto(args.n, args.backend))
