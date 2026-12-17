"""Halving followed by indefinite alternating growth on the same Rule 30 row.

Three moving positions track one- and three-unit payments. At a high
return the physical selector can also release the stationary alarm.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_line.compass_growth_counter_line import encode
from research.compass_growth.counter_rates.compass_growth_counter_rates import MACHINE as FRONT, label, pack, replay as front, script, unpack
from research.general.orbits.orbits import sample
from research.two_ray.overview.two_ray import State


def pc(back, fast, pay):
    return len(FRONT)+8*int(back)+4*int(fast)+pay


def machine():
    table = list(FRONT)
    table[label("loop", 1)] = ("incX", pc(0, 0, 0))
    for back in range(2):
        for fast in range(2):
            table.append(("decY" if back else "decX", pc(back, fast, 1+2*fast),
                          pc(1-back, 1-fast, 0)))
            for pay in range(1, 4):
                table.append(("incX" if back else "incY", pc(back, fast, pay-1)))
    return tuple(table)


MACHINE = machine()


@dataclass(frozen=True)
class Cursor:
    back: int
    fast: int
    pay: int
    active: int
    slow: int
    quick: int

    def read(self, edge):
        count, rem = divmod(edge-self.active-143*self.pay, 143*(2+2*self.fast))
        total, extra = divmod(edge-self.slow, 286)
        if rem or extra or min(count, total) < 0 or self.quick != edge-572*total:
            raise AssertionError(("cursor", self))
        return State(pc(self.back, self.fast, self.pay),
                     *((total, count) if self.back else (count, total)))

    def follow(self, edge, raw, written):
        if raw == self.fast:
            new, idle = ((self.quick, self.slow) if written else (self.slow, self.quick))
            nxt = Cursor(1-self.back, written, 0, new, edge, edge)
            return edge-idle+(4 if written else 7), nxt, idle
        if self.pay:
            nxt = Cursor(self.back, written, self.pay-1,
                         self.active+143, self.slow-286, self.quick-572)
        else:
            nxt = Cursor(self.back, written, 1+2*written,
                         self.active+143, self.slow, self.quick)
        return 572, nxt, None


@dataclass(frozen=True)
class Observation:
    tick: int
    cursor: Cursor
    state: State
    raw: int
    written: int
    delay: int
    result: State


@dataclass(frozen=True)
class Trial:
    backend: str
    first: int | None
    through: int
    edge: int
    events: tuple
    pressed: int | None


def windows(length, rounds, press):
    """Reserve exact cone windows. The actual reads drive the independent replay."""
    t = length+5
    edge = 8+104*length
    c = Cursor(0, 0, 0, edge-286, edge, edge)
    requests = []
    for i in range(rounds):
        for _ in range(6*3**i+2):
            j = c.active
            requests.extend(((t, j-1, 3), (t+1, j+1-c.fast, 1)))
            if press and i+1 == rounds and c.fast and j == edge:
                return requests, (t+1, edge), t+1+208*length+16
            raw = c.fast if j == edge else 1-c.fast
            delay, c, idle = c.follow(edge, raw, 1-raw)
            if idle is not None:
                requests.extend((t+k, idle+k, 1) for k in range(0, edge-idle+1, 143))
            t += delay
    return requests, None, t


def replay(word, rounds=1, backend="auto", press=False):
    if rounds < 1:
        raise ValueError("expected at least one round")
    x, y, b = unpack(word)
    trial, initial = front(word, backend)
    length = len(initial)-1
    edge = 8+104*length
    if trial.first is not None:
        if press:
            raise ValueError("a halted input never enters the growth loop")
        return Trial(trial.backend, trial.first, trial.deadline, edge, (), None)

    requests, edit, through = windows(length, rounds, press)
    receiver = [(t, -2, 4) for t in range(through+1)]
    probes = sorted(set(requests+receiver))
    name, raw = sample(encode(script(x, y), b), probes, backend, flip=edit)
    seen = dict(zip(probes, raw))
    first = next((q[0] for q in receiver if seen[q] == "0011"), None)
    if first != (through if press else None):
        raise AssertionError(("detector", first, through))

    c = Cursor(0, 0, 0, edge-286, edge, edge)
    state = initial[-1].step(MACHINE)
    t = length+5
    events = []
    for i in range(rounds):
        for _ in range(6*3**i+2):
            if state != c.read(edge) or (t-length) % 11 != (9 if c.fast else 5):
                raise AssertionError(("state", t, state, c))
            j = c.active
            left, current, right = map(int, seen[t, j-1, 3])
            written = int(seen[t+1, j+1-c.fast, 1])
            pins = left == 1 and right == current if c.fast else right == 1
            if not pins or current == written or (current == c.fast) != (j == edge):
                raise AssertionError(("physical test", t, c, left, current, right, written))
            changed = edit == (t+1, j+1-c.fast)
            written ^= int(changed)
            delay, nxt, idle = c.follow(edge, current, written)
            result = nxt.read(edge)
            events.append(Observation(t, c, state, current, written, delay, result))
            if changed:
                if result != State(pc(0, 1, 0), 3**(i+1), 0):
                    raise AssertionError(("changed payment", result))
                return Trial(name, first, through, edge, tuple(events), t+1)
            if result != state.step(MACHINE):
                raise AssertionError(("instruction", t, state, result))
            if idle is not None:
                for k in range(0, edge-idle+1, 143):
                    if (int(seen[t+k, idle+k, 1]) == c.fast) != (idle+k == edge):
                        raise AssertionError(("reset", t+k, idle+k))
            c, state, t = nxt, result, t+delay
        if state != State(pc(0, 0, 0), 3**(i+1), 0):
            raise AssertionError(("round", i, state))
    if t != through or press:
        raise AssertionError(("calendar", t, through, edit))
    return Trial(name, first, through, edge, tuple(events), None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--bit", default=1, type=int, choices=(0, 1))
    parser.add_argument("--rounds", default=1, type=int)
    parser.add_argument("--press", action="store_true")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    record = replay(pack(args.x, args.y, args.bit), args.rounds, args.backend, args.press)
    print("site", record.edge, "pressed", record.pressed,
          "first 0011", record.first, "checked through", record.through)
    for event in record.events:
        if event.raw == event.cursor.fast:
            print(event.tick, event.state, "next rate", 1+2*event.written, "next", event.result)
