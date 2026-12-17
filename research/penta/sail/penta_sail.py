"""Find each appointment by paired Rule 30 samples, starting at strobe zero.

Only scan() schedules the moving reader. The orbit sampler knows neither
the table nor the tap sequence. replay() compares to independent Reed
appointments, which still use the tap sequence for that comparison.
"""
import argparse
from dataclasses import dataclass

from research.penta.reed import penta_reed as reed
from research.compass.tally.compass_tally import evolve
from research.penta.veil.penta_veil import Cell, MATCH, compile_row
from research.general.rule30.rule30 import Program


def stamp(t):
    return t + (t << (2 * max(0, t.bit_length() - 1) + 20))


def date(u):
    e = max(0, u.bit_length() - 21) // 3
    return u >> (2 * e + 20)


def alarm(u):
    return reed.alarm(date(u))


def fields(program, u):
    t = date(u)
    half = 1 << reed.address(program, t)
    j, part = divmod((u - stamp(t)) // half, 4)
    return t, half, j, part


def step(program, u, bit):
    if alarm(u):
        return u
    t, half, _, part = fields(program, u)
    if not part:
        return u + (3 if bit else 1) * half
    old = int(part == 3)
    if old == bit:
        return u + (4 - part) * half
    return stamp(reed.step(program, t, old))


class Orbit:
    """Find exact return times by equality of whole clipped suffixes."""
    def __init__(self, row):
        if row.right != "0":
            raise ValueError("a blank right tail is required")
        self.row = row
        self.cycles = {}

    def __call__(self, u, ray):
        if ray not in self.cycles:
            top = self.row.start + len(self.row.data)
            start = sum(self.row[j] << (j-ray) for j in range(ray, top))
            y = start
            cycle = bytearray()
            while True:
                cycle.append(y & 1)
                y = evolve(y, 32)
                if y == start:
                    break
            self.cycles[ray] = cycle
        cycle = self.cycles[ray]
        return Cell(32*u, 32*u+ray, cycle[u % len(cycle)])


@dataclass(frozen=True)
class Visit:
    u: int
    sample: Cell
    later: int


def scan(program, orbit):
    u = 0
    while not alarm(u):
        _, _, j, _ = fields(program, u)
        value = orbit(u, -2-j)
        later = step(program, u, value.bit)
        if later <= u:
            raise AssertionError("nonincreasing date")
        yield Visit(u, value, later)
        u = later


def replay(word, program=MATCH, visits=8):
    """Compare full scans, including the first mismatch, to Reed."""
    orbit = Orbit(compile_row(word))
    reader = scan(program, orbit)
    batches = []
    for request in reed.replay(word, program, visits):
        batch = []
        for j in range(64 * (1 << request.rank) + 1):
            start, end = next(reader), next(reader)
            batch.extend((start, end))
            if start.sample.ray != -2-j or end.sample.ray != -2-j:
                raise AssertionError(("ray", start, end))
            if date(start.u) != request.time or date(end.u) != request.time:
                raise AssertionError(("date", request, start, end))
            if start.sample.bit != end.sample.bit:
                break
        else:
            raise AssertionError(("no mismatch", request))
        if (start.sample.ray != request.observed.ray or
                start.sample.bit != request.observed.bit or
                end.later != stamp(request.later)):
            raise AssertionError(("wrong response", request, start, end))
        batches.append(batch)
    if alarm(batches[-1][-1].later) and next(reader, None) is not None:
        raise AssertionError("failed to stop")
    return batches


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="00,01")
    ap.add_argument("--words", default="10,01")
    ap.add_argument("--events", type=int, default=8)
    args = ap.parse_args()
    if args.events < 1:
        ap.error("use at least one event")
    for w in args.words.split(","):
        batches = replay(w, Program(tuple(args.rules.split(","))), args.events)
        print(w, "visits", sum(map(len, batches)))
        for batch in batches:
            z = batch[-2]
            print(f" {date(z.u)} pairs={len(batch)//2} tick={z.sample.tick}"
                  f" site={z.sample.site} bit={z.sample.bit}")
        print("alarm", alarm(batches[-1][-1].later))


if __name__ == "__main__":
    main()
