"""Live growth with nonperiodic zero decisions and an optional stopping exit."""

import argparse
from dataclasses import dataclass
from functools import cached_property, lru_cache

from research.compass_growth.overview.compass_growth import distances
from research.compass_growth.counter.compass_growth_counter import Layout
from research.compass_growth.counter_stop.compass_growth_counter_stop import Config
from research.compass.tally.compass_tally import calibration, evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


def step(c, cut=False):
    """Independent ordinary instruction table."""
    x, y = c.x, c.y
    if c.pc == "evenX":
        return Config("first", x-1, y) if x else Config("testY", x, y)
    if c.pc == "first":
        return Config("oddX", x, y+1)
    if c.pc == "oddX":
        return (Config("second", x-1, y) if x else
                Config("stop" if cut else "correct", x, y))
    if c.pc == "second":
        return Config("third", x, y+1)
    if c.pc == "third":
        return Config("evenX", x, y+1)
    if c.pc == "correct":
        return Config("testY", x, y+1)
    if c.pc == "testY":
        return Config("putX", x, y-1) if y else Config("evenX", x, y)
    if c.pc == "putX":
        return Config("testY", x+1, y)
    if c.pc == "stop":
        return c
    raise ValueError("unknown PC")


@dataclass(frozen=True)
class Sheet:
    m: int

    @cached_property
    def track(self):
        return Layout(2*((5*self.m+3)//8)+1)

    @property
    def length(self):
        return 2*self.m+self.m//2

    @property
    def period(self):
        return self.track.period(0)

    @property
    def finish(self):
        return self.track.finish(0)

    @property
    def ray(self):
        return self.track.ray(0)-self.track.n

    @property
    def aux(self):
        return self.track.aux(0)-self.track.n

    @property
    def lag(self):
        return (-self.aux-1)//2-self.finish+1

    @property
    def low(self):
        return max(0, 6*self.m-1)*self.period

    @property
    def high(self):
        return self.low+2*self.period

    @property
    def precision(self):
        return self.high.bit_length()


@lru_cache(maxsize=128)
def sheet(m):
    if m < 0:
        raise ValueError("negative scale")
    return Sheet(m)


def initial(x, y):
    if min(x, y) < 0:
        raise ValueError("negative register")
    d = sheet(x+y+1)
    return d, d.low+d.finish-(2*y+1)


def encode(x, y):
    """The full finite patch, with blank tails on both sides."""
    _, t = initial(x, y)
    return Row(f"{evolve(1 << (2*t), t):0{2*t+1}b}"[::-1], -2*t)


def forward(m, k):
    pairs, r = divmod(k, 5)
    a, b = 2*pairs, 3*pairs
    return (Config("evenX", m-a, b), Config("first", m-a-1, b),
            Config("oddX", m-a-1, b+1), Config("second", m-a-2, b+1),
            Config("third", m-a-2, b+2))[r]


def backward(m, v):
    if v == 2*m+1:
        return Config("correct", 0, m-1)
    return Config("putX" if v % 2 else "testY", (2*m-v)//2, v//2)


def read(row, d):
    """Balance and instruction from the direction and unary marker."""
    tip = d.ray+1+cone(row, d.ray+1, 1).find("1")
    if tip <= d.ray or not row[tip+1] or tip % 2:
        raise ValueError("missing marker")
    v = d.finish+tip//2
    if row[d.ray] and 0 <= v <= 2*d.m+1:
        return backward(d.m, v)
    if not row[d.ray] and 0 <= v <= d.length:
        return forward(d.m, d.length-v)
    raise ValueError("outside instruction window")


def decode(row, precision):
    """Single snapshot, independent of the clock and current launch index."""
    t = 0
    for i, dist in enumerate(distances(precision)):
        t |= (row[-dist] ^ calibration("1", dist, t)) << i
    m = 0
    while t >= sheet(m).high:
        m += 1
    d = sheet(m)
    offset = t-d.low
    if m and precision >= d.precision:
        if d.finish-2*m-1 <= offset <= d.finish:
            return m, t, backward(m, d.finish-offset)
        k = offset-d.period-d.finish+d.length
        if 0 <= k <= d.length:
            return m, t, forward(m, k)
    raise ValueError("invalid snapshot or insufficient precision")


@dataclass(frozen=True)
class Event:
    tick: int
    mass: int
    config: Config
    old: int
    flag: int
    written: int
    aux: int
    received: int | None
    command: str
    target: int
    wait: int | None


@dataclass(frozen=True)
class Switch:
    tick: int
    mass: int
    original: int
    replacement: int
    changed_in_window: int


@dataclass(frozen=True)
class Replay:
    events: tuple
    choices: tuple
    halt: int | None
    last_tick: int
    radius: int
    switch: Switch | None


def dial(m, correction):
    """The launch block plus the correction from the physical selector."""
    return 4*(3*m//2)+2*correction


def copy_wait(d, target, correction):
    q = sheet(target)
    return (q.low+q.finish-(2*target+correction)
            -(dial(d.m, correction)*d.period+d.finish))


def replay(x, y, through=None, *, cut=False, switch=None):
    """Advance one exact moving suffix, with no schedule of future phases.

    The scale limit sizes the retained interval only. Rays below it cannot
    affect the interval. Delays and subsequent scales use physical writes.
    """
    d, epoch = initial(x, y)
    if through is None:
        through = d.m
    if through < d.m:
        raise ValueError("scale limit is smaller than X+Y+1")
    if switch is not None and (switch < 2 or switch > through or cut):
        raise ValueError("switch needs a growing run and a scale from 2 through the limit")
    radius = distances(sheet(through).precision)[-1]
    word = evolve(1 << radius, epoch)
    c = Config("putX", x, y)
    tick = 0
    events = []
    choices = []
    halt = None
    changed = None
    while True:
        row = Row(f"{word:0{radius+1}b}"[::-1], -radius)
        observed = read(row, d)
        snapshot = decode(row, d.precision)
        if snapshot != (d.m, epoch+tick, observed) or observed != c:
            raise AssertionError(("snapshot", tick, snapshot, observed, c))
        old, aux, flag = row[d.ray], row[d.aux], row[d.ray+2]
        later = evolve(word, 1)
        new = later >> (radius+d.ray) & 1
        if new != old ^ flag:
            raise AssertionError(("physical write", tick, old, flag, new))
        if ((c.pc in ("evenX", "oddX") and flag != (c.x == 0)) or
                (c.pc == "testY" and flag != (c.y == 0))):
            raise AssertionError(("zero test", c, flag))
        command, wait, used = "more", 1, 1
        received = None
        target = d.m
        if old and not new:
            command = "start"
            wait = d.period-d.length
        elif not old and new:
            used = d.lag
            later = evolve(later, used-1)
            received = later >> (radius+d.aux) & 1
            if received == aux:
                raise AssertionError(("lost auxiliary write", tick))
            correction = 1-received
            if switch == d.m:
                # Separate diagnostic. At the completed write splice the
                # opposite phase below the unchanged high rays.
                other = 1-correction
                date = dial(d.m, other)*d.period+d.finish+used
                alternate = evolve(1 << radius, date)
                diff = later ^ alternate
                if diff.bit_length()-1 != radius+d.aux:
                    raise AssertionError("wrong switch boundary")
                changed = Switch(tick+used, d.m, received, 1-received, diff.bit_count())
                later = alternate
                epoch = date-tick-used
                received = later >> (radius+d.aux) & 1
                correction = 1-received
            choices.append(correction)
            if cut and correction:
                command, wait, halt = "stop", used, tick+used
            else:
                command = "correct" if correction else "copy"
                target = 3*d.m//2+correction
                if target > through:
                    wait = None
                else:
                    wait = copy_wait(d, target, correction)
                    if wait <= used:
                        raise AssertionError(("late selector", tick))
        events.append(Event(tick, d.m, c, old, flag, new, aux, received, command, target, wait))
        if switch == d.m and received is not None:
            c = Config("correct" if correction else "testY", c.x, c.y)
        else:
            c = step(c, cut)
        if (c.pc == "stop") != (halt is not None):
            raise AssertionError(("stop", tick, c))
        if halt is not None or wait is None:
            if switch is not None and changed is None:
                raise ValueError("switch scale was not reached")
            return Replay(tuple(events), tuple(choices), halt, tick+used, radius, changed)
        if wait < used:
            raise AssertionError(("delay", tick, wait, used))
        word = evolve(later, wait-used)
        tick += wait
        d = sheet(target)


def one_site(backend="auto"):
    """Scale.three, using a single physical edit of the full finite seed's orbit.

    The completed write is flipped after sampling it. The chosen tap is
    above the edit throughout both redirected legs, up to the next X-zero.
    """
    x = replay(0, 0, 3).events[-1]
    d = sheet(x.mass)
    tick = x.tick+d.lag
    site = tick+d.aux
    correction = x.received  # complement the edited bit
    target = 3*x.mass//2+correction
    q = sheet(target)
    start = x.tick+copy_wait(d, target, correction)
    y_end = start+2*target+correction
    x_end = y_end+q.period
    jobs = list(range(start, y_end+1))+list(range(x_end-q.length, x_end+1))
    windows = [(tick, site, 1)]+[(t, t+q.ray, 1-q.ray) for t in jobs]
    used, raw = sample(encode(0, 0), windows, backend, flip=(tick, site))
    if int(raw[0]) != x.received or not d.aux < q.ray:
        raise AssertionError("switch condition")
    c = Config("testY", 0, 4)
    clock = start
    visits = []
    for t, word in zip(jobs, raw[1:]):
        z = Row(word, q.ray)
        if t != clock or read(z, q) != c:
            raise AssertionError(("redirect", t, c))
        visits.append((t, c))
        new = z[q.ray] ^ (z[q.ray+1] | z[q.ray+2])
        clock += q.period-q.length if z[q.ray] and not new else 1
        c = step(c)
    return used, (tick, site), tuple(visits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--through", type=int, help="largest launch index retained")
    parser.add_argument("--cut", action="store_true", help="halt at the first odd-X zero")
    parser.add_argument("--switch", type=int, help="reroute a completed selector at this scale")
    args = parser.parse_args()
    run = replay(args.x, args.y, args.through, cut=args.cut, switch=args.switch)
    print("choices", run.choices, "halt", run.halt, "last tick", run.last_tick,
          "radius", run.radius)
    if run.switch:
        print(run.switch)
    print("    tick   m       PC     X     Y   old  zero  write  next  command")
    for e in run.events:
        c = e.config
        print(f"{e.tick:8d} {e.mass:3d} {c.pc:>8} {c.x:5d} {c.y:5d} {e.old:5d}"
              f" {e.flag:5d} {e.written:6d} {e.target:5d}  {e.command}")
