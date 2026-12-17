"""Observe seven-label Rule 30 transfers from one unaligned moving pulse."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_stop.compass_growth_counter_stop import Board
from research.compass.tally.compass_tally import evolve
from research.double.live.double_live import detector, seed
from research.double.live_cycle.double_live_cycle import State, Visit, delay, snapshot, step
from research.double.live_transfer.double_live_transfer import control, cue
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def install(i, j):
    """The only positive 1 is at 1−R. Its position depends on total mass."""
    d = Board(i, j)
    b = "1"*i + "10" + "10"*i + "10"*j + "10"
    c = "11"*i + "1"*j + "111"
    return seed(b, c, 1 << -d.ray)


def signal(d):
    """Moving launch word relative to the direction ray, left to right."""
    return f"{evolve(1 << -d.ray, d.start) | 1:0{1-d.ray}b}"[::-1]


def moving(d, t, raw, later):
    """Use the direction, approaching pair and zero flag. No auxiliary ray."""
    out, flag = int(raw[0]), int(raw[2])
    if int(later[0]) != out ^ flag:
        raise AssertionError(("write", t, raw, later))
    k = raw.index("1", 1)
    if raw[k:k+2] != "11" or (k+d.ray)%2:
        raise AssertionError(("marker", t, raw))
    age = -(k+d.ray)//2
    left, got = (d.finish-age)//2, (age-d.start)//2
    mid = (age-d.start)%2
    if min(left, got) < 0 or flag != (age == d.finish):
        raise AssertionError(("zero test", t, age, flag))
    if out:
        s = State("addY" if mid else "drain", left, got)
    else:
        s = State(("addX" if mid else "back")+str(got%2), got, left)
    return Visit(t, s, "moving", flag, d.p+d.start-d.finish if flag else 1)


@dataclass(frozen=True)
class Replay:
    backend: str
    visits: tuple[Visit, ...]
    enable: int | None
    launch: int | None
    hit: int | None


def observe(row, n, ticks, backend="auto"):
    """Only the current windows and mass select visits and the restart."""
    if ticks < 0:
        raise ValueError("negative time")
    d = Board(n, 0)
    radius = max(121, 64*n+120)
    windows = [(t, site, width) for t in range(ticks+2)
               for site, width in ((-radius, 2*radius+1), (t+1, 1-d.ray))]
    used, raw = sample(row, windows, backend)
    visits, due = [], 0
    enable = launch = hit = None
    alarm, target = detector(False), signal(d)
    for t in range(ticks+1):
        fixed, pulse = raw[2*t:2*t+2]
        stop = False
        if t == due:
            if enable is None:
                here = Row(fixed, -radius)
                if control(here) == "grow":
                    enable = t
            if enable is None:
                state = snapshot(n, here, backend)
                stop = state.pc == "stop"
                v = Visit(t, state, "fixed", here[-121], cue(here)[1])
                due += v.delay
                visits.append(v)
            elif launch is None and pulse != target:
                due += 1
            else:
                if launch is None:
                    launch = t
                    if launch-enable >= 2*d.p:
                        raise AssertionError(("wait", enable, launch))
                    last = visits[-1]
                    visits[-1] = Visit(last.tick, last.state, "fixed", last.sensor, t-last.tick)
                v = moving(d, t, pulse, raw[2*t+3])
                visits.append(v)
                due += v.delay
        if (fixed[radius-64:radius+3] == alarm) != stop:
            raise AssertionError(("detector", t, stop))
        if stop:
            hit = t
    return Replay(used, tuple(visits), enable, launch, hit)


def replay(i, j, rounds=2, backend="auto", *, ticks=None):
    """Cross-check the independent observer against the source instructions."""
    if rounds < 0:
        raise ValueError("negative rounds")
    if ticks is None:
        ticks = delay(i, j)+2*Board(i, j).p*(rounds+1)
    result = observe(install(i, j), i+j, ticks, backend)
    expected = State("drain", i, j)
    for v in result.visits:
        if v.state != expected:
            raise AssertionError(("source", v, expected))
        expected = step(expected)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--ticks", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    a = replay(args.x, args.y, args.rounds, args.backend, ticks=args.ticks)
    print(a.backend, "enable", a.enable, "launch", a.launch, "stop", a.hit)
    print("   Tick   Window    Label      X      Y   Tap   Delay")
    for v in a.visits:
        print(f"{v.tick:7d}   {v.window:6}    {v.state.pc:6} {v.state.x:5d}  {v.state.y:5d}"
              f"   {v.sensor:3d}   {v.delay:5d}")
