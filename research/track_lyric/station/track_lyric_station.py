"""A calibrated, stationary one-pass reader for an ordinary Queue installation.

The measurement dates and the XOR table are from the header alone. A finite
test horizon limits only the precomputation here. The verified reader has
no uniform finite calibration, and its decisions may precede the moving
clearances whose values it recovers.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_lyric.west.track_lyric_west import advance, check_reverse, clipped, width


@dataclass(frozen=True)
class Tap:
    date: int
    correction: bytes

    def mask(self, n):
        """Station.half, with canonical representatives 0 through 2**i-1."""
        sign, index = divmod(-n, len(self.correction))
        return self.correction[index] ^ (sign & 1)


@dataclass(frozen=True)
class Calibration:
    taps: tuple[tuple[Tap, Tap], ...]
    delays: tuple[int, ...]
    horizon: int


def calibrate(program, count, limit=10_000_000):
    """Build all polarities before the input is supplied.

    Obtain all dates, then advance one blank-header suffix in increasing
    time order. The bit at distance d is valid for any wider suffix.
    """
    if count <= 0:
        raise ValueError("positive command count required")
    board = Board(0, header(program))
    if (board.P << (3*count-1)) > limit:
        raise ValueError("raise the blank-panel calibration limit")
    times = board.offsets(3*count)
    west = times[-1]
    jobs, entries = [], {}
    for i, t in enumerate(times):
        if i % 3 == 0:
            continue
        entries[i] = bytearray(1 << i)
        for d in range(1 << i):
            jobs.append((board.P*d+1+t, i, d))
    row = int(board.header[::-1], 2) << west
    clock = 0
    for t, i, d in sorted(jobs):
        row = evolve(row, t-clock)
        clock = t
        entries[i][d] = (row >> (west-times[i])) & 1
    taps = [Tap(times[i], bytes(v)) for i, v in entries.items()]
    return Calibration(tuple(zip(taps[::2], taps[1::2])),
                       tuple(map(body, program.rules)), clock)


@dataclass(frozen=True)
class Clock:
    q: int = 0
    pending: int | None = 0


@dataclass(frozen=True)
class Reading:
    k: int
    raw: tuple[int, int]
    before: Clock
    settled: Clock
    after: Clock | None
    low: int
    last: int | None

    @property
    def choice(self):
        return "1" if not self.low else ("empty" if self.last else "0")


def read(taps, k, q, raw):
    a = raw[0] ^ taps[0].mask(q+(1 << (3*k)))
    b = raw[1] ^ taps[1].mask(q+(3 << (3*k))) if a else None
    return a, b


def listen(cal, k, mark, raw):
    """The transition has no access to an input, reference word or orbit."""
    taps = cal.taps[k]
    q, pending = mark.q, mark.pending
    low, last = read(taps, k, q, raw)
    if pending is not None and last:
        q += pending << (3*k)
        pending = None
        low, last = read(taps, k, q, raw)
    if last:
        after = None
    elif pending is None:
        after = Clock(advance(cal.delays, q, True, not low), None)
    else:
        m = cal.delays[k % len(cal.delays)] if not low else 0
        pos = width(pending) if pending else 0
        after = Clock(q+((1+2*low) << (3*k)), pending+(m << (3*pos)))
    return Reading(k, raw, mark, Clock(q, pending), after, low, last)


def receive(cal, origin):
    """Consume consecutive samples, retaining only clock and first bit."""
    mark = Clock()
    for k, taps in enumerate(cal.taps):
        raw = tuple(origin(tap.date) for tap in taps)
        r = listen(cal, k, mark, raw)
        yield r
        if r.after is None:
            return
        mark = r.after


def replay(program, word, cal, backend="auto", limit=10_000_000):
    """Read site 0 and cross-check actual moving contacts independently.

    Only the last validation uses the abstract source. Neither the schedule
    nor any stationary transition uses that source.
    """
    data = header(program)
    P = Board(0, data).P
    stamp = P*(body(word)+1)+1
    if stamp > limit:
        raise ValueError("raise the row preparation limit")
    stop = cal.taps[-1][1].date
    row = clipped(data, stamp, stop)
    dates = [tap.date for pair in cal.taps for tap in pair]
    if any(a >= b for a, b in zip(dates, dates[1:])):
        raise AssertionError("not a causal column schedule")
    _, bits = sample(row, [(t, 0, 1) for t in dates], backend)
    origin = dict(zip(dates, map(int, bits)))
    readings = tuple(receive(cal, origin.__getitem__))
    checks = [(t, 0, 1, b) for t, b in origin.items()]
    physical = []
    for k, (_, tape) in enumerate(program.states(word, len(cal.taps)-1)):
        r = readings[k]
        if r.choice != (tape[:1] or "empty"):
            raise AssertionError("incorrect recovered head")
        q = ((body(tape)+1) << (3*k)) - body(word)-1
        if r.settled.pending is None and q != r.settled.q:
            raise AssertionError("incorrect physical launch time")
        calls = []
        for d, (n, bit, tap) in enumerate(zip((1, 3), (r.low, r.last), cal.taps[k]), 1):
            if bit is None:
                continue
            t = P*(q+(n << (3*k)))
            # Every tap i is periodic with period P*2**(i+1) in the
            # moving frame, proved by Station.reduced. Retain the actual
            # physical date when feasible. Always report the original date.
            u = t if t <= limit else t % (P << (3*k+d+1))
            if u > limit:
                raise ValueError("raise the independent contact check limit")
            checks.append((u, u-tap.date, 1, bit))
            calls.append((t, t-tap.date, bit))
        physical.append(tuple(calls))
    if len(readings) != len(physical):
        raise AssertionError("stationary run length differs")
    check_reverse(data, stamp, -stop, sorted(checks))
    return readings, tuple(physical)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="0,10")
    ap.add_argument("--word", default="1")
    ap.add_argument("--count", type=int, default=3)
    ap.add_argument("--limit", type=int, default=10_000_000)
    args = ap.parse_args()
    prog = Program(tuple(args.rules.split(",")))
    cal = calibrate(prog, args.count, args.limit)
    amount = sum(len(t.correction) for pair in cal.taps for t in pair)
    print(f"Precomputed {amount} correction bits through blank tick {cal.horizon}")
    readings, physical = replay(prog, args.word, cal, limit=args.limit)
    for r, calls in zip(readings, physical):
        dates = tuple(t.date for t in cal.taps[r.k])
        label = "period-reduced" if any(t > args.limit for t, _, _ in calls) else "direct"
        print(f"{r.k}  site 0 at {dates}  raw {r.raw}  {r.choice}  moving {calls}  {label}")


if __name__ == "__main__":
    main()
