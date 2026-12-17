"""Exact short-calendar replay of TrackLyricWestRapidCM.

The receiver reads one raw cell per enabled tick and stores just q,
live and B. The replay harness skips silent gaps by the proved ordering.
It verifies each omitted dyadic shift on the entire observed suffix.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import Observer, body, header
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Program
from research.track_lyric.west.track_lyric_west import advance, check_reverse, clipped, index, lag, log2, slot, span


def pitch(q):
    return 64 << (q+1).bit_length()


def date(P, q, i, d):
    return P*(pitch(q)*slot(P, q, i, d)+lag(q, d))


def decode(P, t):
    zone = log2(t//P//(131072*P))//3
    stride = 128 << zone
    E = t//P//stride
    h, i = divmod(E//8, P*stride)
    return max(0, h-1), i, E % 8


def path(P, t):
    return t-3-decode(P, t)[1]


@dataclass(frozen=True)
class Mark:
    q: int = 0
    live: bool = False
    b: int = 0

    def packed(self):
        return 4*self.q+2*self.live+self.b


def listen(P, book, mark, t, raw):
    """One raw tick. A false report flag means continue unchanged or advance."""
    i = decode(P, t)[1]
    q, live = mark.q, mark.live
    if i < span(P, q):
        if t == date(P, q, i, 4*live+1):
            if mark.b:
                return Mark(advance(book, q, live, raw), live), False
            if raw:
                if live:
                    return Mark(), True
                return Mark(1+(book[0] << (3*index(q))), True), False
        if t == date(P, q, i, 4*live):
            return Mark(q, live, raw), False
    return mark, False


@dataclass(frozen=True)
class Sample:
    tick: int
    reduced: int
    ray: int
    raw: int
    before: Mark
    after: Mark
    report: bool


def stream(P, book, sensor, limit):
    """Skip gaps between consecutive enabled dates using the slot order theorem."""
    mark = Mark()
    previous = -1
    while limit:
        q, live = mark.q, mark.live
        for i in range(span(P, q)):
            for d in (4*live, 4*live+1):
                t = date(P, q, i, d)
                if t <= previous or decode(P, t) != (q, i, d):
                    raise AssertionError("slot order or inversion failure")
                previous = t
                if not (q+1)**3 <= t < 262144*P**2*(q+1)**3:
                    raise AssertionError("date outside cubic bounds")
                reduced = P*lag(q, d)
                ray = path(P, t)-t
                bit = sensor(reduced, ray)
                nxt, halt = listen(P, book, mark, t, bit)
                yield Sample(t, reduced, ray, bit, mark, nxt, halt)
                if halt:
                    return
                mark = nxt
            if (mark.q, mark.live) != (q, live):
                if mark.q <= q:
                    raise AssertionError("non-increasing command")
                if live:
                    limit -= 1
                break
        else:
            raise AssertionError("no first nonzero pair")


def cycles(row, readings, limit):
    """Measure the first dyadic return of each required moving suffix."""
    left = min(r.ray for r in readings)
    start = int(cone(row, left, row.start+len(row.data))[::-1], 2)
    x = start
    periods = {}
    t, step = 0, 1
    while t+step <= limit:
        x = evolve(x, step)
        t += step
        step = t
        least = left+(x ^ start).bit_length()
        for sample in readings:
            if sample.ray >= least:
                periods.setdefault(sample.ray, t)
        if x == start:
            for sample in readings:
                if (sample.tick-sample.reduced) % periods[sample.ray]:
                    raise AssertionError("calendar fails a required return")
            return periods
    raise ValueError("raise the period limit for this suffix")


def replay(program, word, live_limit=2, limit=2_000_000, suffix=64):
    if not program.rules[0] or not word.startswith("1"):
        raise ValueError("a productive first high is required")
    if live_limit < 1 or suffix < 1:
        raise ValueError("positive command count and suffix width required")
    data = header(program)
    P = Board(0, data).P
    book = tuple(map(body, program.rules))
    stamp = P*(body(word)+1)+1
    if stamp > limit:
        raise ValueError("raise the replay limit for this input")
    row = clipped(data, stamp, suffix)
    raw = Observer(row, len(book), len(data))

    def sensor(t, ray):
        if t > limit:
            raise ValueError("raise the replay limit for this command")
        if ray < -suffix:
            raise ValueError("increase the moving suffix width")
        return int(raw.window(t, ray, ray+1))

    reads = list(stream(P, book, sensor, live_limit))
    periods = cycles(row, reads, limit)
    queries = sorted((r.reduced, r.reduced+r.ray, 1, r.raw) for r in reads)
    check_reverse(data, stamp, min(periods), queries)
    return P, periods, reads


def decisions(readings):
    for b, a in zip(readings[::2], readings[1::2], strict=True):
        if b.after != a.before or b.raw != a.before.b or b.ray != a.ray:
            raise AssertionError("broken B-to-A handoff")
        if a.raw or b.raw:
            yield a, f"{a.raw}{b.raw}"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--live", type=int, default=2)
    parser.add_argument("--suffix", type=int, default=64)
    parser.add_argument("--limit", type=int, default=2_000_000)
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    P, periods, reads = replay(p, args.word, args.live, args.limit, args.suffix)
    print("P", P, "raw checks", len(reads), "max dyadic return", max(periods.values()))
    print("mode q k column AB final tick site ray")
    for r, code in decisions(reads):
        mode = "live" if r.before.live else "survey"
        print(mode, r.before.q, index(r.before.q), -3-r.ray, code, r.tick, r.tick+r.ray, r.ray)
    print("HALT" if reads[-1].report else "live at cutoff")


if __name__ == "__main__":
    main()
