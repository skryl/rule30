"""Persistent unary storage and a causal transfer direction in Rule 30."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.double.live_ladder.double_live_ladder import Ladder, State, STROBE, front, install
from research.general.rule30.rule30 import Row


def stride(n):
    return 1 << (n+2)


class Visit(NamedTuple):
    tick: int
    tap: int
    state: State
    mass: int
    mode: int
    direction: int
    flag: int


class Lift(Ladder):
    """Use upper moving rays for the register and a deeper one for direction."""

    def arm(self, tick, n):
        """Initialize the mass observed at the fixed handoff and set boost mode."""
        if n < 1 or not n % 2:
            raise ValueError("an odd positive handoff is required")
        u = tick+STROBE
        for j in range(n+2):
            if self.tap(j).at(u) != (j != n):
                u += STROBE*(1 << j)
        return n+1, u

    def increment(self, tick, n, mode):
        """Add one physical bead. Only the next two positions require probes."""
        t = tick+STROBE*(1 << n)
        if self.tap(n+1).at(t):
            t += STROBE*(1 << (n+1))
        if self.tap(n+2).at(t) != mode:
            t += STROBE*(1 << (n+2))
        return t

    def decrement(self, tick, n, mode):
        """Remove one physical bead from a positive register and set its mode."""
        if n < 1:
            raise ValueError("empty register")
        t = tick+STROBE*(1 << (n-1))
        if self.tap(n).at(t) != mode:
            t += STROBE*(1 << n)
        return t

    def gate(self, tick, old, n):
        """Find a high run, then reuse it one full direction period later."""
        jump = STROBE*stride(n)
        for j in range(max(old+1, n+2), self.max_level+1):
            p = 1 << (j-n-2)
            if p <= 2*n:
                continue
            tap = self.tap(j)
            run = 0
            for s in range(2*p+2*n+1):
                if tap.at(tick+jump*s):
                    run += 1
                elif run <= 2*n:
                    run = 0
                else:
                    start = s-2*n-1
                    return j, tick+jump*(2*p+start)
        raise ValueError(f"no direction gate within level limit {self.max_level}")

    def observe(self, tick, j):
        """Read the current unary word, marker and active direction if needed."""
        n = 0
        while n < j and self.tap(n).at(tick):
            n += 1
        mode = self.tap(n+1).at(tick)
        if mode:
            state = State("boost" if n % 2 else "grow", n, 0)
            return Visit(tick, j, state, n, 1, 0, 0)
        if not n % 2 or j < n+2:
            raise ValueError("invalid transfer checkpoint")
        tap = self.tap(j)
        jump = STROBE*stride(n)
        direction = tap.at(tick)
        flag = direction ^ tap.at(tick+jump)
        for k in range(2*n+1):
            if tap.at(tick+(k+1)*jump) != direction:
                break
        else:
            raise ValueError("missing direction edge")
        a, b = k//2, n-(k+1)//2
        if direction:
            state = State("addY" if k % 2 else "drain", a, b)
        else:
            state = State(("addX" if k % 2 else "back")+str(b % 2), b, a)
        return Visit(tick, j, state, n, 0, direction, flag)

    def route(self, visit):
        """Choose a delay from the physical probes, independently of source labels."""
        tick, j, _, n, mode, direction, flag = visit
        if mode:
            t = self.increment(tick, n, n % 2)
            return (j, t) if n % 2 else self.gate(t, j, n+1)
        jump = STROBE*stride(n)
        if not flag:
            return j, tick+jump
        if direction:
            return j, tick+jump*((1 << (j-n-2))-2*n)
        return j, tick+jump+STROBE*(1 << (n+1))

    def fork(self, visit):
        """Flip just the new direction write and replay the opposite leg.

        Return the edited launch through the next zero flag in absolute time.
        The suffix at the write is all that can influence these observations.
        """
        tick, j, _, n, mode, direction, flag = visit
        if mode or not (direction and flag):
            raise ValueError("expected an empty-X turn")
        jump = STROBE*stride(n)
        written = tick+jump
        _, start = self.route(visit)
        site = self.tap(j).site
        fresh = Ladder(self.row, j)
        suffix = []
        while fresh.site >= site:
            fresh._extend()
            bit = (fresh.one >> (written % fresh.period)) & 1
            suffix.append(str(bit))
        if suffix[-1] != "0":
            raise AssertionError("expected a falling direction write")
        suffix[-1] = "1"
        branch = Lift(Row("".join(reversed(suffix)), site), j)
        if [branch.tap(k).site for k in range(j+1)] != [self.tap(k).site for k in range(j+1)]:
            raise AssertionError("edited tap addresses changed")
        return [branch.observe(t-written, j)._replace(tick=t)
                for t in range(start, start+(2*n+1)*jump, jump)]


def replay(row, rounds, backend="auto", max_level=25):
    """Read both stages and end on the next boost after the requested rounds."""
    if rounds < 0:
        raise ValueError("expected a nonnegative round count")
    early = front(row, backend)
    if early[-1].alarm:
        return early, []
    q = Lift(row, max_level)
    j, t = q.arm(early[-1].tick, early[-1].state.x)
    visits = [q.observe(t, j)]
    while rounds:
        j, t = q.route(visits[-1])
        v = q.observe(t, j)
        visits.append(v)
        if v.mode and v.mass % 2:
            rounds -= 1
    return early, visits


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("x", type=int)
    p.add_argument("y", type=int)
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument("--max-level", type=int, default=25)
    p.add_argument("--fork", action="store_true", help="replay each edited return as well")
    args = p.parse_args()
    row = install(args.x, args.y)
    early, visits = replay(row, args.rounds, max_level=args.max_level)
    for v in early:
        print(v.tick, "fixed", *v.state, "sensor", v.sensor, "alarm", int(v.alarm))
    q = Lift(row, args.max_level)
    for v in visits:
        print(v.tick, "ray", v.tap, *v.state, "mass", v.mass, "mode", v.mode, "flag", v.flag)
        if args.fork and v.direction and v.flag:
            branch = q.fork(v)
            print("edited leg", branch[0].tick, *branch[0].state, "to", branch[-1].tick, *branch[-1].state)


if __name__ == "__main__":
    main()
