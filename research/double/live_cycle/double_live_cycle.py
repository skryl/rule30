"""Seven-label counter program with a stationary stop and recurring transfers."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_growth.counter_stop.compass_growth_counter_stop import Board, read
from research.compass.tally.compass_tally import evolve
from research.double.live.double_live import detector, seed
from research.double.live_transfer.double_live_transfer import State, control, cue
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def step(s):
    """After an odd return, jump back to the first X test."""
    v = s.step()
    return State("drain", v.x, v.y) if v.pc == "grow" else v


def delay(i, j):
    """Alignment tick for the two windows, common to both outcomes."""
    if min(i, j) < 0:
        raise ValueError("expected natural registers")
    return 64*(2*i+j+2)+59


def prior(d, tick):
    """Warm-up ticks in LiveCycle.prior."""
    return d.p*(4*(tick//d.p)+3)+d.start-tick


def install(i, j):
    """The moving window is always prepared, even on halting inputs."""
    d = Board(i, j)
    word = evolve(1 << -d.aux, prior(d, delay(i, j)))
    b = "1"*i + "10" + "10"*i + "10"*j + "10"
    c = "11"*i + "1"*j + "111"
    return seed(b, c, word)


def snapshot(n, row, backend="auto"):
    """Read an initial-phase checkpoint using only its mass and current cells."""
    if n < 0:
        raise ValueError("expected a nonnegative mass")
    pc = control(row)
    if pc in ("grow", "stop"):
        return State("drain" if pc == "grow" else "stop", n, 0)
    pending = pc.startswith("add")
    offset = 184 if pending else 121
    k = n
    if n:
        windows = [(64*u+offset, 0, 1) for u in range(n)]
        _, bits = sample(row, windows, backend)
        if "1" in bits:
            k = bits.index("1")
    other = n-k-pending
    if pc in ("drain", "addY"):
        return State(pc, k, other)
    return State(pc, other, k)


def cycling(s):
    """Project the moving window's test and increment labels."""
    labels = {"testX": "drain", "putY": "addY", "testY": "back", "putX": "addX"}
    label = labels[s.pc[:-1]]
    if label == "back":
        label += str(1-int(s.pc[-1]))
    elif label == "addX":
        label += s.pc[-1]
    return State(label, s.x, s.y)


@dataclass(frozen=True)
class Visit:
    tick: int
    state: State
    window: str
    sensor: int
    delay: int


@dataclass(frozen=True)
class Replay:
    backend: str
    ticks: int
    visits: tuple[Visit, ...]
    hit: int | None


def replay(i, j, rounds=2, backend="auto", *, ticks=None):
    """Validate one uninterrupted orbit against the two-counter program.

    Read the phase change from four sites. Each instruction takes its
    delay and test from the selected window. Check the stop word at every
    tick, including the intervals between instructions and after a halt.
    """
    if rounds < 0 or (ticks is not None and ticks < 0):
        raise ValueError("expected a nonnegative horizon")
    d = Board(i, j)
    n = i+j
    row = install(i, j)
    launch = delay(i, j)
    end = launch+4*d.p*rounds if ticks is None else ticks
    radius = max(121, 64*n+120)
    windows = []
    for t in range(end+2):
        # Capture both windows in advance, without assuming the branch.
        if t <= launch:
            windows.append((t, -radius, 2*radius+1))
        else:
            windows.append((t, -64, 67))
        windows.append((t, t+1, 1-d.aux))
    used, raw = sample(row, windows, backend)
    visits, hit, due = [], None, 0
    moving = False
    expected = State("drain", i, j)
    alarm = detector(False)
    for t in range(end+1):
        bits = raw[2*t]
        stop = False
        if t == due:
            if not moving:
                here = Row(bits, -radius)
                moving = control(here) == "grow"
            if moving:
                a = Row(raw[2*t+1], d.aux)
                b = Row(raw[2*t+3], d.aux)
                e = read(d, t, a, b)
                if e.exit:
                    raise AssertionError(("unexpected exit", t, e))
                visit = Visit(t, cycling(e.config), "moving", e.flag, e.delay)
            else:
                state = snapshot(n, here, backend)
                nxt, wait = cue(here)
                if ("drain" if nxt == "grow" else nxt) != step(state).pc:
                    raise AssertionError(("next label", t, state, nxt))
                stop = state.pc == "stop"
                visit = Visit(t, state, "fixed", here[-121], wait)
            if visit.state != expected:
                raise AssertionError(("source", expected, visit))
            visits.append(visit)
            expected = step(expected)
            due = t+visit.delay
        observed = (bits[radius-64:radius+3] if t <= launch else bits) == alarm
        if observed != stop:
            raise AssertionError(("detector", t, stop))
        if observed:
            hit = t
    return Replay(used, end+1, tuple(visits), hit)


def intervention(i, j, backend="auto"):
    """Flip only the last stationary Y sensor. Compare both windows 57 ticks later."""
    d = Board(i, j)
    t = delay(i, j)
    windows = [(t, -121, 124), (t, t+1, 1-d.aux)]
    row = install(i, j)
    plain, changed = [sample(row, windows, backend, flip=f)[1]
                      for f in (None, (t-57, -121))]
    a, b = (Row(raw[0], -121) for raw in (plain, changed))
    if (plain[1] != changed[1] or a[-64] == b[-64] or
            (control(a) == "grow") == (control(b) == "grow")):
        raise AssertionError(("last sensor", a, b))
    return control(a), control(b)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--ticks", type=int, help="override the final sample tick")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = replay(args.x, args.y, args.rounds, args.backend, ticks=args.ticks)
    print(result.backend, "ticks", result.ticks, "stop", result.hit)
    print("   Tick   Window    Label      X      Y   Tap   Delay")
    for v in result.visits:
        print(f"{v.tick:7d}   {v.window:6}    {v.state.pc:6} {v.state.x:5d}  {v.state.y:5d}"
              f"   {v.sensor:3d}   {v.delay:5d}")
