"""One moving external probe for the running digit-sum machine.

The station receives four fixed bits and the head's presence at home.
The head reads one bit at its current site every ten outward ticks.
An independent checker relates each such read to a later DEC Y visit.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_chase.compass_growth_counter_race_chase import Order, route, taps
from research.compass_growth.counter_race_sum.compass_growth_counter_race_sum import encode, source
from research.two_ray.overview.two_ray import State


class Head(NamedTuple):
    place: int = 0
    mode: str = "idle"
    dial: int = 0
    phase: int = 0

    @property
    def wants(self):
        return self.mode == "scan" and self.phase == 0


class Watch(NamedTuple):
    pc: tuple = ("check", 0)
    save: int = 0
    wait: int = 289
    head: Head = Head()


class Event(NamedTuple):
    tick: int
    pc: tuple
    pins: int
    head: Head
    order: Order


class Probe(NamedTuple):
    tick: int
    distance: int
    sample: int
    expected: int


class Result(NamedTuple):
    pc: tuple
    tick: int
    events: tuple
    probes: tuple
    first: int | None


def expected(dial):
    return bit(108+389*dial)


def command(head, action):
    """Only a head at the station can receive a command."""
    if head.place:
        return head
    if action == "credit" and head.mode == "idle":
        return Head(0, "scan", 0, 1)
    if action == "reset":
        return Head()
    return head


def gait(head, sample=None):
    x, mode, r, i = head
    if mode == "idle":
        return head
    if mode == "scan":
        if not i:
            if sample not in (0, 1):
                raise ValueError("one bit required")
            if sample != expected(r):
                return Head(x, "hold", 0, 417-22*((r+12) % 13))
        if i == 9:
            return Head(x+1, mode, (r+1) % 143, 0)
        return Head(x, mode, r, i+1)
    if mode == "hold":
        return Head(x, "home") if i <= 1 else Head(x, mode, 0, i-1)
    if mode == "home":
        return Head(max(0, x-(i == 11)), mode, 0, (i+1) % 12)
    raise ValueError("unknown head mode")


def tick(p, watch, word, sample=None):
    """Finite controller plus a local change of position."""
    pc, save, wait, head = watch
    if wait:
        return Watch(pc, save, wait-1, gait(head, sample)), None
    order = route(p, pc, save, word, head.place == 0)
    head = gait(command(head, order.action), sample)
    return Watch(order.pc, order.save, order.delay-1, head), order


def rows(row, *, flip=None):
    """Rule 30 bitsets including the negative region visited by the head."""
    left = row.start
    if left > -2 or row.right != "0" or len(row.left) != 143:
        raise ValueError("expected periodic left and blank right")
    if any(int(v) != bit(11+left-i) for i, v in enumerate(row.left)):
        raise ValueError("incorrect exterior phase")
    bits = int(row.data[::-1], 2)
    t = 0
    while True:
        if flip is not None and t == flip[0]:
            bits ^= 1 << (flip[1]-left)
        yield bits, left
        edge = 12+39*t+left
        wider = (bits << 2) | bit(edge-2) | (bit(edge-1) << 1)
        bits = wider ^ ((wider >> 1) | (wider >> 2))
        left -= 1
        t += 1


def sample_at(head, bits, left):
    return bits >> (5-head.place-left) & 1 if head.wants else None


def decode(p, row):
    """Run with no supplied bound, source table, history or input amounts."""
    if p < 0:
        raise ValueError("negative parameter")
    stream = rows(row)
    watch = Watch()
    probes, events = [], []
    for t, (bits, left) in enumerate(stream):
        frame = bits >> (-2-left)
        if frame & 15 == 12:
            raise AssertionError(("early detector hit", t))
        if not watch.wait and watch.pc[0] in ("stop", "bonus"):
            first = None
            if watch.pc == ("stop",):
                for delay in range(1, 34):
                    data, low = next(stream)
                    if data >> (-2-low) & 15 == 12:
                        first = t+delay
                        break
                if first is None or first-t not in (8, 22, 33):
                    raise AssertionError(("detector timing", t, first))
            return Result(watch.pc, t, tuple(events), tuple(probes), first)
        word = taps(frame)
        sample = sample_at(watch.head, bits, left)
        if sample is not None:
            probes.append(Probe(t, watch.head.place, sample, expected(watch.head.dial)))
        nxt, order = tick(p, watch, word, sample)
        if order is not None:
            events.append(Event(t, watch.pc, word, watch.head, order))
        watch = nxt


def check(p, x, y, row):
    """Compare after parking. No part of this log is fed back to the head."""
    out = decode(p, row)
    pcs, machine = source(p)
    state = State(0, x, y)
    due = {e.tick: e for e in out.events}
    for probe in out.probes:
        visit = due[probe.tick+probe.distance]
        if visit.pc[0] != "down" or probe.sample ^ probe.expected != visit.pins >> 1 & 1:
            raise AssertionError(("delayed Y read", probe, visit))
    for event in out.events:
        nxt = state.step(machine)
        if (pcs[state.pc], pcs[nxt.pc]) != (event.pc, event.order.pc):
            raise AssertionError(("source step", state, event, nxt))
        if event.pc[0] in ("boot", "refill") and (state.x == 0) != (event.head.place == 0):
            raise AssertionError(("debit", state, event))
        state = nxt
    if out.pc != pcs[state.pc]:
        raise AssertionError(("end state", state, out.pc))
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
    for probe in result.probes:
        if args.trace or probe.sample != probe.expected:
            print("probe", probe, "DEC Y at", probe.tick+probe.distance)
    for event in result.events:
        if args.trace or event.order.action == "reset":
            print(event.tick, event.pc, "to", event.order.pc, event.order.action)
    print("parked", result.pc, "at", result.tick, "visits", len(result.events),
          "reads", len(result.probes), "first 0011", result.first)
