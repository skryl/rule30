"""Flip one raw cell in a reached Keel visit and keep scanning.

In a right-moving frame an exact suffix is sufficient. Evolve its
entire packed state to the edit by cycle reduction, toggle bit zero
once, and evolve again. No dates or queue records are edited.
"""
import argparse
from itertools import islice

from research.compass.tally.compass_tally import evolve
from research.penta.keel.penta_keel import MATCH, Orbit, Q, Program, Row, alarm, fit, replay, scan, ticket
from research.penta.veil.penta_veil import Cell

DOUBLE = Program(("11",))


def install(word):
    depth = Q.distance(2*len(word)+1)
    value = evolve(5 << depth, 32*fit(word)+1)
    return Row(f"{value:0{depth+3}b}"[::-1], -depth)


class Once:
    def __init__(self, row, u):
        self.before = Orbit(row)
        self.ray, self.u = row.start, u
        self.before(u, self.ray)
        period = len(self.before.cycles[self.ray])
        value = int(row.data[::-1], 2)
        raw = evolve(value, 32*(u % period))
        self.after = Orbit(Row(f"{raw ^ 1:0{len(row.data)}b}"[::-1], row.start))

    def __call__(self, u, ray):
        if u < self.u:
            return self.before(u, ray)
        if ray < self.ray:
            raise AssertionError("outside retained suffix")
        z = self.after(u-self.u, ray)
        return Cell(32*u, 32*u+ray, z.bit)


def intervene(word, program, k, commands):
    """Compare changes to an ordinary interpreter starting at the edited head."""
    past = replay(word, program, k)
    u = past[-1].later
    if alarm(u):
        raise ValueError("reached empty before the requested intervention")
    row = install(word)
    altered = scan(program, Once(row, u))
    if list(islice(altered, len(past))) != past:
        raise AssertionError("different history before the edit")
    phase, old = list(program.states(word, k))[-1]
    if ticket(u).k != k or ticket(u).n or phase != k % len(program.rules):
        raise AssertionError(("bad arrival", k, phase))
    changed = "".join(str(1-int(b)) for b in old)
    rotated = Program(program.rules[phase:] + program.rules[:phase])
    result = []
    for i, (q, queue) in enumerate(rotated.states(changed, commands)):
        if alarm(u) != (not queue):
            raise AssertionError(("wrong exhaustion test", i, queue))
        if i == commands or not queue:
            break
        event = next(altered)
        if event.u != u or event.sample.bit != int(queue[0]):
            raise AssertionError(("wrong edited head", i, queue, event))
        result.append(event)
        app = rotated.rules[q] if queue[0] == "1" else ""
        result.extend(islice(altered, len(app)))
        u = result[-1].later
    return result, alarm(u)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--command", type=int, default=50)
    args = ap.parse_args()
    if args.command < 0:
        ap.error("use a nonnegative index")
    a, b = map(install, ("10", "01"))
    print("input cells", (a.start, 2), "differences",
          [i for i in range(a.start, 3) if a[i] != b[i]])
    for w in ("10", "01"):
        v, report = intervene(w, MATCH, 3, 25)
        print(w, "after edit", "samples", len(v), "alarm", report)
    k = args.command
    v, report = intervene("1", DOUBLE, k, k+1)
    print("doubling at", k, "lows", sum(1-x.sample.bit for x in v), "alarm", report)


if __name__ == "__main__":
    main()
