"""One (11,00) installation per width and scan depth, with an all-tick empty clock."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan.cyclic_scan import VERTICAL, match, next_tape, pairs
from research.cyclic.scan_echo.cyclic_scan_echo import Reading, blocks, fresh, read_times, tap
from research.hidden_tile.balance.hidden_tile_balance import MARKER, cutoff, install
from research.general.orbits.orbits import sample


def literals(word, depth):
    """The geometry and timing stripe use only the depth and input width."""
    if not isinstance(depth, int) or depth < 0:
        raise ValueError("expected a nonnegative scan depth")
    w = pairs(word)
    m = len(w)
    return ("0" * (4*m+21*depth*m) + "".join(a for a, _ in w)*m
            + "".join(p+"0"*15 for p in w))


def width(m, depth):
    return 21*(depth+1)*m+m*m


def date(m, depth, low=0):
    return 1224+7140*width(m, depth)+1326*low


def seed(word, depth):
    return install(literals(word, depth), len(pairs(word))+1)


@dataclass(frozen=True)
class Layout:
    m: int
    depth: int

    @property
    def n(self):
        return 10*(self.depth+1)*self.m

    @property
    def shift(self):
        return 6936+697*self.n+7140*self.m*self.m

    def head(self, s):
        return -518-140760*(self.depth-s)*self.m+2*int(s > 0)

    def write(self, s):
        return self.shift+(fresh(self.n, 10*s*self.m) if s else 27)

    def end(self, s):
        return self.shift+221*self.n+140760*(s+1)*self.m-5712

    def arrive(self, s, i):
        return self.shift+tap(self.n, 10*(s*self.m+i))+2*int(s > 0)

    def checks(self, odd):
        for i in range(self.m):
            t, j = self.arrive(0, i), self.head(0)
            x = j-t+self.write(0)
            for u in (self.shift, self.write(0)):
                yield u, x, 4
                yield u, x-935, 3
            yield t, j, 4
            yield t+1, j, 1
            yield t+2, j-1, 7
            yield t+935, j, 3
            yield t+940, j, 1
            for s in range(1, self.depth+1):
                a, b, y = self.arrive(s, i), self.write(s), self.head(s)
                yield b, y-a+b-3, 7
                yield a, y-3, 7
                for r in read_times(a, odd):
                    yield r, y, 1


@dataclass(frozen=True)
class Result:
    backend: str
    spatial: int | None
    vertical: int | None
    empty_command: int | None
    printed: str
    readings: tuple
    contacts: str
    edit: tuple | None


def replay(word, depth=0, *, force=None, backend="auto"):
    """Measure every alarm tick and all potential slots on a single trajectory.

    vertical is the start of the seven-cell trace. The online decision
    is available six ticks later. No expected output enters the sampler.
    """
    p, odd = pairs(word), len(word) % 2
    m = len(p)
    layout = Layout(m, depth)
    if force is not None and (not isinstance(force, int) or not 0 <= force <= m):
        raise ValueError('trial outside the installation')
    trials = [(date(m, depth, i)-1020, 149, 1) for i in range(m+1)]
    edit = None if force is None else trials[force][:2]
    row = seed(word, depth)
    horizon = cutoff(width(m, depth), m+1)+10
    keys = [(t, -13, 14) for t in range(horizon+1)]
    keys.extend(trials)
    keys.extend(set(layout.checks(odd)))
    keys.sort()
    engine, frames = sample(row, keys, backend, flip=edit)
    seen, vertical, spatial = {}, [], None
    for (t, j, n), frame in zip(keys, frames):
        if (j, n) == (-13, 14):
            vertical.append(frame[0])
            if frame[1:] == MARKER and spatial is None:
                spatial = t
        else:
            seen[t, j, n] = frame
    match(len(vertical), horizon+1, "all detector ticks")
    t0 = "".join(vertical).find(VERTICAL)
    column = t0 if t0 >= 0 else None

    # Check the raw orbit against independent successive CTS transitions.
    phase, pending = next_tape(word)
    match(phase, odd, "source phase")
    out, scans, empty = "", [], None
    for s in range(depth+1 if m else 0):
        j, b, limit = layout.head(s), layout.write(s), layout.end(s)
        tape, heads, due = "", "", []
        for i in range(m):
            t = layout.arrive(s, i)
            x = j-t+b
            if not s:
                a, c = p[i]
                match((seen[layout.shift, x, 4], seen[layout.shift, x-935, 3]),
                      ("0110", "010"), "vacant slots")
                high, low = seen[b, x, 4], seen[b, x-935, 3]
                match((high, low), (a+"10"+a, "00"+c), "simultaneous write")
                match((seen[t, j, 4], seen[t+935, j, 3]), (high, low), "arrival")
                if high[0] == "1":
                    tape += high[:2]
                    heads += seen[t, j, 4][0] + seen[t+1, j, 1]
                    due.extend((t, t+1))
                if low[2] == "1":
                    tape += low[:2]
                    heads += seen[t+935, j, 3][0] + seen[t+940, j, 1]
                    due.extend((t+935, t+940))
                out += blocks(seen[t+2, j-1, 7], odd)
            else:
                stored = blocks(seen[b, x-3, 7], odd)
                match(blocks(seen[t, j-3, 7], odd), stored, "returned block")
                tape += stored
                if stored:
                    for r in read_times(t, odd):
                        heads += seen[r, j, 1]
                        due.append(r)
        match((tape, heads), (pending, pending), ("storage and serial read", s))
        match(due, sorted(set(due)), "strict ordering")
        if not all(b < t < limit for t in due):
            raise AssertionError("read outside scan")
        if s:
            match(scans[-1].cutoff+6183, b, "separation")
        scans.append(Reading(j, b, limit, tape, tuple(due), heads))
        phase, pending = next_tape(pending, phase)
        if not s:
            match(out, pending, "next generated tape")
            if not pending:
                empty = len(word)+len(tape)
    if not m:
        empty = 0
    else:
        match(scans[-1].cutoff, date(m, depth), "earliest possible contact")
    expected = None if empty is None else date(m, depth)+663*(empty-len(word))
    stop = m+1 if empty is None else (empty-len(word))//2
    if force is not None and force >= stop:
        raise ValueError("forced trial must be earlier than the unedited first report")
    # sample observes the pre-edit site at the trial itself.
    end = stop+1 if force is None else force+1
    contacts = "".join(seen[key] for key in trials[:end])
    match(contacts, ("0"*stop+"1")[:min(end, m+1)], "site 149")
    if edit:
        expected = edit[0]+1020
    match(spatial, expected, "first spatial report")
    match(column, None if expected is None else expected+42, "first vertical report")
    return Result(engine, spatial, column, empty, out, tuple(scans), contacts, edit)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--depth", type=int, default=0)
    cli.add_argument("--force", type=int, help="flip site 149 at an earlier trial number")
    cli.add_argument("--backend", default="auto")
    opts = cli.parse_args()
    print(replay(opts.word, opts.depth, force=opts.force, backend=opts.backend))
