"""Read a live Rule 30 contact and watch its fixed four-cell alarm.

An optional calibrated observer checks Queue commands independently
on the same row. The alarm tests only absolute sites -2 through 1.
"""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer, check, header, launch
from research.compass_queue.splice.compass_queue_splice import Calibrated
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PATTERN = 0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7


def bit(i):
    return str(PATTERN >> (i % 143) & 1)


LEFT = "".join(bit(50-i) for i in range(143))


def site(n):
    if n < 0:
        raise ValueError("negative flight distance")
    return 9+13*n


def point(n, r):
    if r < 0:
        raise ValueError("negative spacer count")
    return site(n)+121+143*r


def spacer(n, r):
    """Only the cell two sites below the terminal differs from the wall."""
    width = point(n, r)-site(n)-4
    return "".join("1" if j == width-2 else bit(51+j) for j in range(width))


def encode(program, word, n=0, k=1, payload=""):
    """End the spacer at the first retained Queue tap, in increasing sites."""
    if k < 0:
        raise ValueError("negative tap index")
    payload = binary(payload)
    q = Board(0, header(program))
    distance = q.distance(k)
    u = evolve(int(q.header[::-1], 2) << distance, q.P*launch(0, word)+1)
    upper = f"{u:0{distance+len(q.header)}b}"[::-1]
    x = Row(payload+upper, site(n)+4, LEFT)
    return x, x.start+len(payload)+distance


@dataclass(frozen=True)
class Reading:
    backend: str
    low: int | None
    alarm: int | None


def scan(row, n, ticks, backend="auto"):
    """Return the first complete pair with a low and the first literal 0011."""
    if ticks < 0:
        raise ValueError("negative replay duration")
    a = site(n)
    windows = [(t, -2, 4) for t in range(ticks+1)]
    for k in range(ticks//11):
        windows.extend(((11*k+10, a+3, 1), (11*k+11, a+3, 1)))
    used, values = sample(row, sorted(windows), backend)
    pairs = "".join(v for v in values if len(v) == 1)
    low = next((i//2 for i in range(0, len(pairs), 2) if pairs[i:i+2] != "11"), None)
    readings = (s for s in values if len(s) == 4)
    alarm = next((t for t, v in enumerate(readings) if v == "0011"), None)
    due = None if low is None else 11*(low+1)+18+26*n
    expected = due if due is not None and due <= ticks else None
    if alarm != expected:
        raise AssertionError(("unexpected alarm", low, alarm, due))
    return Reading(used, low, alarm)


def wire(program, word, n=0, k=1, r=0, backend="auto"):
    row, _ = encode(program, word, n, k, spacer(n, r))
    pin = row[point(n, r)]
    arrival = 26*(n+10+11*r)
    result = scan(row, n, arrival+44, backend)
    prediction = (None, None) if pin else (21+26*r, arrival)
    if (result.low, result.alarm) != prediction:
        raise AssertionError((pin, result, prediction))
    return pin, result


class Loaded(Calibrated):
    """Compute the reference at phase zero from the already mounted row."""

    def __init__(self, program, word, row, offset):
        centered = Row(row.data, row.start-offset, row.left, row.right)
        shape = len(program.rules), len(header(program))
        Observer.__init__(self, centered, *shape)
        self.reference = Observer(centered, *shape)
        self.age = launch(0, word)
        self.taps = {}

    def ray(self, q, t, j):
        pos = self.site(q, j)
        raw = self.window(t, pos, pos+1)
        ref = self.reference.window(q.P*(-self.age % (2 << j)), pos, pos+1)
        return str(int(raw != ref))

    def target(self, q, j):
        return self.reference.window(q.P*(-self.age % (1 << j)), self.site(q, j)+1, -1)


def replay(program, word, n=0, k=1, payload="", steps=2, backend="auto"):
    if steps < 1:
        raise ValueError("nonpositive event bound")
    row, d = encode(program, word, n, k, payload)
    obs = Loaded(program, word, row, d)
    events = []
    for _ in range(steps):
        events.append(obs.observe())
        if events[-1].halted:
            break
    check(program, word, events)
    return obs.verify(backend), events, obs.taps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="")
    parser.add_argument("--word", default="1")
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--tap", type=int, default=1)
    parser.add_argument("--periods", type=int, default=0)
    parser.add_argument("--payload", help="replace the standard spacer by a binary word")
    parser.add_argument("--ticks", type=int, default=1000, help="duration with a custom payload")
    parser.add_argument("--steps", type=int, default=0, help="also replay Queue commands")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    n, k, r = args.distance, args.tap, args.periods
    if args.payload is None:
        payload = spacer(n, r)
        pin, result = wire(p, args.word, n, k, r, args.backend)
        print(f"Tap {k} at site {point(n, r)}, bit {pin}")
    else:
        payload = args.payload
        row, _ = encode(p, args.word, n, k, payload)
        result = scan(row, n, args.ticks, args.backend)
    print(f"{result.backend} first low pair {result.low}, first 0011 at {result.alarm}")
    if args.steps:
        used, events, taps = replay(p, args.word, n, k, payload, args.steps, args.backend)
        print(f"{used} verified {len(events)} commands with tap coordinates {taps}")
        for event in events:
            print(event)
