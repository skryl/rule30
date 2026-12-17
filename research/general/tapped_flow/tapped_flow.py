"""A fixed-time word of live selective writes on one Rule 30 orbit.

The choices below are measurements. No event writes or replaces a cell.
Only the separate diagnostic edits a copy to test dependence.
"""
import argparse
from dataclasses import dataclass

from research.general.ruler.ruler import PERIOD
from research.general.tapped.tapped import Rail


@dataclass(frozen=True)
class Decision:
    active: int
    delayed: int
    stride: int
    base: int

    @property
    def wait(self):
        return (20 if self.stride < 5 else 16) + 2*self.delayed

    @property
    def cost(self):
        return self.wait + self.stride


def inspect(samples):
    """Read the entry and ten following samples. A is the raw selector."""
    assert len(samples) == 11
    for stride in (1, 3, 5, 7):
        for base in (0, 1):
            if all(samples[k+stride][1:] == (b ^ a, d ^ (1-a))
                   for k, (a, b, d) in enumerate(samples[:4]) if b == base):
                a, b, _ = samples[0]
                return Decision(a, b ^ base, stride, base)
    raise AssertionError("no setting found")


@dataclass(frozen=True)
class Event:
    stage: int
    start: int
    decision: Decision
    initial: tuple
    ready: tuple
    final: tuple

    @property
    def period(self):
        return 4**self.stage

    @property
    def reading(self):
        return self.start+self.period*self.decision.wait

    @property
    def end(self):
        return self.start+self.period*self.decision.cost

    def verify(self):
        a, b, d = self.ready
        u = self.decision
        assert u.active == a == self.initial[0]
        assert b == u.base
        assert self.final[1:] == (b ^ a, d ^ (1-a))
        assert 21 <= u.cost <= 25


class Orbit:
    """Exact suffix of the periodic-background orbit.

    Indices are measured in units of 384 ticks. Cache by the period of
    the suffix beginning at the last retained tap. The simulation never
    uses cells to its left.
    """

    def __init__(self, stages):
        if stages < 1:
            raise ValueError("expected a positive number of stages")
        self.stages = stages
        self.rail = Rail(2*stages+1)
        self.cache = [self.rail.initial]
        self.modulus = 1 << len(self.rail.pos)

    def row(self, k):
        k %= self.modulus
        while k >= len(self.cache):
            self.cache.append(self.rail.advance(self.cache[-1], PERIOD))
        return self.cache[k]

    def bits(self, k):
        return self.rail.bits(self.row(k))

    def sample(self, k, j):
        return self.bits(k)[2*j:2*j+3]

    def issue(self, k, j):
        return inspect([self.sample(k+4**j*i, j) for i in range(11)])

    def step(self, k, j):
        u = self.issue(k, j)
        event = Event(j, k, u, self.sample(k, j),
                      self.sample(k+4**j*u.wait, j), self.sample(k+4**j*u.cost, j))
        event.verify()
        return event

    def walk(self, k, stages=None):
        if stages is None:
            stages = self.stages
        if not 0 <= stages <= self.stages:
            raise ValueError("insufficient taps")
        events = []
        for j in range(stages):
            e = self.step(k, j)
            if j:
                assert e.decision.active == events[-1].final[2]
            events.append(e)
            k = e.end
        return events

    def data(self, bits):
        """All literal taps, with no constraints on the clocks."""
        if len(bits) > len(self.rail.pos):
            raise ValueError("insufficient taps")
        k = 0
        for i, b in enumerate(bits):
            if self.bits(k)[i] != b:
                k += 1 << i
        assert self.bits(k)[:len(bits)] == tuple(bits)
        return k

    def place(self, word, program=False):
        """Literal data in even taps, or a prescribed destination word.

        The odd tap in each pair sets the deadline and imposes no
        restriction on the even data bit.
        """
        if len(word) > self.stages:
            raise ValueError("insufficient taps")
        k = t = 0
        for j, bit in enumerate(word):
            value = self.sample(k+t, j)[0] if program else self.bits(k)[2*j]
            if value != bit:
                k += 4**j
            u = self.issue(k+t, j)
            if u.cost != 23:
                k += 2*4**j
            t += 23*4**j
        assert k < 4**len(word)
        for event, b in zip(self.walk(k, len(word)), word):
            assert event.decision.cost == 23
            assert b == (event.decision.active if program else self.bits(k)[2*event.stage])
        return k

    def round(self, k, width, m):
        return self.walk(k + 35*4**width*m)

    def diagnostic(self, event):
        """Flip A with its local phase code. Keep all other taps unchanged.

        Compare both resulting destinations and the next actual writes.
        """
        i = 2*event.stage
        if i+4 >= len(self.rail.pos):
            raise ValueError("include one more stage")
        k, p = event.reading, event.period
        goal = list(self.bits(k))
        goal[i] ^= 1
        r, = [r for r in range(1, 32, 2)
              if self.bits(k+r*p)[i:i+5] == tuple(goal[i:i+5])]
        rail = self.rail
        x, y = self.row(k), self.row(k+r*p)
        low = (1 << rail.pos[i+4])-1
        z = (x & low) | (y & ~low)
        assert rail.bits(z) == tuple(goal)
        assert x >> (rail.pos[i]+1) == z >> (rail.pos[i]+1)
        v = rail.advance(z, PERIOD*p*event.decision.stride)
        alt = rail.bits(v)[i:i+3]
        assert alt[1] != event.final[1] and alt[2] != event.final[2]
        next_event = self.step(event.end, event.stage+1)
        changed = self.step(event.end+r*p, event.stage+1)
        assert changed.decision.active != next_event.decision.active
        assert changed.decision.active == alt[2]
        for sample, u in ((changed.ready, changed.decision.wait),
                          (changed.final, changed.decision.cost)):
            actual = rail.advance(v, PERIOD*4*p*u)
            assert rail.bits(actual)[i+2:i+5] == sample
        return rail.support(x, z), alt, next_event, changed


def show(bits):
    return "".join(map(str, bits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="binary digits in order of increasing tap index")
    parser.add_argument("--program", action="store_true", help="prescribe destinations")
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--extra", type=int, default=1, help="show this many more steps")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    if not args.word or set(args.word)-set("01") or args.extra < 1 or args.rounds < 1:
        parser.error("supply a binary word and positive lengths")
    w = tuple(map(int, args.word))
    board = Orbit(len(w)+args.extra)
    k = board.place(w, args.program)
    print(f"initial phase {k}, literal even taps {show(board.bits(k)[:2*len(w):2])}")
    print("round stage   entry    read   write    A B D       A B D  selected")
    for m in range(args.rounds):
        events = board.round(k, len(w), m)
        for e in events:
            a = "B" if e.decision.active else "D"
            print(f"{m:5} {e.stage:5} {(e.start-k)*PERIOD:7} {(e.reading-k)*PERIOD:7} "
                  f"{(e.end-k)*PERIOD:7}    {' '.join(map(str,e.ready))}   ->  "
                  f"{' '.join(map(str,e.final))}     {a}")
            if not m and args.diagnostic and e.stage < len(w):
                edits, alt, _, changed = board.diagnostic(e)
                print(f"      copy differs at {edits}, write {show(alt)}, "
                      f"next selects {'B' if changed.decision.active else 'D'}")


if __name__ == "__main__":
    main()
