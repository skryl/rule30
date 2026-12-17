"""Four stationary taps and a pair of external finite-state walkers.

The station sees only sites 4, 5, 6, 13 and the scout's presence.
The two positions store the unbounded information. Neither walker
writes to the row. The logs and the source table only check the run.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_store.compass_growth_counter_race_store import frames
from research.compass_growth.counter_race_sum.compass_growth_counter_race_sum import dispatch, encode, source
from research.two_ray.overview.two_ray import State


class Point(NamedTuple):
    place: int = 0
    mode: str = "idle"
    phase: int = 0


class Pair(NamedTuple):
    scout: Point = Point()
    courier: Point = Point()


class Watch(NamedTuple):
    pc: tuple = ("check", 0)
    save: int = 0
    wait: int = 289
    team: Pair = Pair()


class Order(NamedTuple):
    pc: tuple
    delay: int
    save: int
    action: str


class Event(NamedTuple):
    tick: int
    pc: tuple
    pins: int
    team: Pair
    order: Order


class Result(NamedTuple):
    pc: tuple
    tick: int
    events: tuple
    meets: tuple
    first: int | None


def gait(w):
    """One local move. Only the finite mode and phase select motion."""
    x, mode, r = w
    if mode == "idle":
        return w
    if mode == "waiting":
        return Point(x, "outward") if r <= 1 else Point(x, mode, r-1)
    if mode == "outward":
        dx = (5*r+20)//16-(5*r+15)//16
        return Point(x+dx, mode, (r+1) % 16)
    if mode == "pursuing":
        return Point(x+1, mode)
    if mode == "home":
        dx = (5*r+5)//6-5*r//6
        return Point(max(0, x-dx), mode, (r+1) % 6)
    raise ValueError("unknown mode")


def command(team, action):
    """Only idle walkers at the station can depart. Reset is local too."""
    scout, courier = team
    if action == "credit":
        if scout.place == 0 and scout.mode == "idle":
            return Pair(Point(0, "waiting", 153), courier)
    elif action == "start":
        if courier.place == 0 and courier.mode == "idle":
            return Pair(scout, Point(0, "pursuing"))
    elif action == "reset":
        return Pair(scout if scout.place else Point(), courier if courier.place else Point())
    elif action != "none":
        raise ValueError("unknown command")
    return team


def meeting(team):
    return team.scout.place == team.courier.place and team.courier.mode == "pursuing"


def walk(team):
    if meeting(team):
        h = gait(Point(team.scout.place, "home"))
        return Pair(h, h)
    return Pair(gait(team.scout), gait(team.courier))


def route(p, pc, save, word, here):
    """The observation at a decision is five bits."""
    if pc[0] in ("stop", "bonus", "grow"):
        return Order(pc, 1, 0, "none")
    nxt, delay, new_save = dispatch(p, pc, word, not here, save)
    action = "none"
    if pc[0] == "carry" and word & 4:
        action = "credit"
    elif pc[0] in ("boot", "refill") and here:
        action = "reset"
    elif pc[0] == "boot":
        action = "start"
    return Order(nxt, max(1, delay), new_save, action)


def tick(p, watch, word):
    """One step per ordinary tick, without a time index or a history tape."""
    pc, save, wait, team = watch
    if wait:
        return Watch(pc, save, wait-1, walk(team)), None
    order = route(p, pc, save, word, team.scout.place == 0)
    team = command(team, order.action)
    return Watch(order.pc, order.save, order.delay-1, walk(team)), order


def taps(frame):
    return (frame >> 6 & 7) | (frame >> 12 & 8)


def observe(p, words):
    """The signal generator has no access to the raw detector."""
    if p < 0:
        raise ValueError("negative program parameter")
    watch = Watch()
    events, meets = [], []
    for t, word in enumerate(words):
        if not watch.wait and watch.pc[0] in ("stop", "bonus"):
            return Result(watch.pc, t, tuple(events), tuple(meets), None)
        if meeting(watch.team):
            meets.append((t, watch.team.scout.place))
        nxt, order = tick(p, watch, word)
        if order is not None:
            events.append(Event(t, watch.pc, word, watch.team, order))
        watch = nxt
    raise ValueError("incomplete observations")


def decode(p, row):
    """Record the independent stationary report as the observer runs."""
    stream = frames(row)
    first = None

    def words():
        nonlocal first
        for t, frame in enumerate(stream):
            if frame & 15 == 12 and first is None:
                first = t
            yield taps(frame)

    out = observe(p, words())
    if first is not None:
        raise AssertionError(("early detector hit", out.tick, first))
    if out.pc == ("stop",):
        first = next((out.tick+d for d in range(1, 34) if next(stream) & 15 == 12), None)
        if first is None or first-out.tick not in (8, 22, 33):
            raise AssertionError(("detector timing", out.tick, first))
    return out._replace(first=first)


def check(p, x, y, row):
    """Only after the station parks, compare every instruction and meeting."""
    out = decode(p, row)
    pcs, machine = source(p)
    state = State(0, x, y)
    meets = []
    if out.tick > 289+286*(x+40*y+2):
        raise AssertionError(("parking bound", out.tick))
    for event in out.events:
        nxt = state.step(machine)
        if (pcs[state.pc], pcs[nxt.pc]) != (event.pc, event.order.pc):
            raise AssertionError(("source instruction", state, event, nxt))
        if event.pc[0] in ("boot", "refill"):
            if (state.x == 0) != (event.team.scout.place == 0):
                raise AssertionError(("debit", state, event))
            if event.pc[0] == "boot" and state.x:
                meets.append((event.tick+65*state.x, 65*state.x))
        state = nxt
    if out.pc != pcs[state.pc] or tuple(meets) != out.meets:
        raise AssertionError(("end state", out.pc, state, meets, out.meets))
    return out


def replay(p, x, y, *, full=False):
    return check(p, x, y, encode(p, x, y, full=full))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p", "x", "y"):
        parser.add_argument(name, type=int)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--trace", action="store_true")
    args = parser.parse_args()
    result = replay(args.p, args.x, args.y, full=args.full)
    for event in result.events:
        if args.trace or event.order.action in ("start", "reset"):
            print(event.tick, event.pc, "to", event.order.pc, event.order.action)
    print("meetings", result.meets)
    print("parked", result.pc, "at", result.tick, "visits", len(result.events),
          "first 0011", result.first)
