"""Feed the stationary external receiver from literal Rule 30 interruptions."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.track.cable.track_cable import Packet, Receiver
from research.track.seed.track_seed import Start, install
from research.track.singleton.track_singleton import body


class Divider:
    """Traveling eight-state stages. Remove the pipeline fill latency."""

    def __init__(self, n):
        # Stage i is n-1-i places east of the sweep origin. At generation
        # one its incoming age is n-i, with n-1-i preceding virtual ages.
        self.count, self.inbox = [], []
        for i in range(n):
            offset = n-1-i
            self.count.append((offset >> (3*i)) % 8)
            a = offset+1
            flag = None
            for _ in range(i):
                if a % 8:
                    flag = bool(a % 2)
                    break
                a //= 8
            self.inbox.append(flag)

    def tick(self):
        earlier = None
        for i, current in enumerate(self.inbox):
            self.inbox[i] = earlier
            if current is None:
                self.count[i] = (self.count[i]+1) % 8
                if self.count[i]:
                    current = bool(self.count[i] % 2)
            earlier = current
        return earlier


class Sender:
    def __init__(self, n, literal=False):
        self.divider = Divider(n)
        self.literal = literal
        self.known = set()
        self.live = {}
        self.flight = {}
        self.reflected = deque([None]*(n+2))
        self.breaks = {}

    def tick(self, g, raw):
        if self.literal:
            self.flight = {x-1: p for x, p in self.flight.items()}
        if g:
            early = self.divider.tick()
            if early is None:
                self.live[0] = 0
            else:
                self.flight[g if self.literal else 2*g] = Packet(early, False)
        following = {}
        for d, phase in self.live.items():
            for i in ((d-1, d) if d else (0,)):
                if raw[i] == "0":
                    message = Packet(phase == 0, i not in self.known)
                    self.known.add(i)
                    distance = g-d
                    assert distance >= 0
                    key = distance if self.literal else g+distance
                    assert key not in self.flight
                    self.flight[key] = message
                    self.breaks[g-d//2] = (g, distance-len(self.reflected)+(d-i), i)
                    break
                if i in self.known:
                    phase = (phase+1) % 3
            else:
                following[d+2] = phase
        self.live = following
        self.reflected.append(self.flight.pop(0 if self.literal else g, None))
        return self.reflected.popleft()


class Impact(NamedTuple):
    age: int
    launch_x: int
    generation: int
    site: int
    value: int


class Report(NamedTuple):
    backend: str
    opening: int | None
    heads: list
    completions: list
    stop: int | None
    impacts: list


def replay(tape, rules, until, backend="auto", width=64, literal=False):
    if width < 2 or until < 0:
        raise ValueError("invalid horizon or width")
    n = len(tape)
    initial = install(tape)
    tip = n+2
    while True:
        windows = []
        for g in range(until+1):
            windows.append((g, g-tip+1-width, width))
        engine, data = sample(initial, windows, backend)
        tx, boot, rx = Sender(n, literal), Start(initial, n), Receiver(rules)
        returns = deque([False]*n)
        current = tape
        heads, completed = [], []
        opening = stop = None
        for g in range(until+1):
            if any(d >= width for d in tx.live):
                width *= 2
                break
            p = tx.tick(g, data[g][::-1])
            assert (p is not None) == (g >= tip+2 and (g-tip) % 2 == 0)
            if p is not None:
                a = (g-tip)//2
                rank = (a & -a).bit_length()-1
                assert p == Packet(rank % 3 == 0, rank >= 3*n and a == 1 << rank)
            wire = boot.tick(p)
            if wire is not None and opening is None:
                opening = g
                assert g == tip+2*(body(tape)+1)+n
            report = False
            for name, k, value in rx.tick(wire):
                if name == "head":
                    assert k == len(heads) and value == int(current[0])
                    a = (body(current)+2) << (3*k)
                    assert g == tip+2*a+n+k
                    heads.append((g, -n-k, value))
                    current = current[1:]+(rules[k % len(rules)] if value else "")
                elif name == "done":
                    assert k == len(completed)+1
                    a = (body(current)+1) << (3*k)
                    assert g == tip+2*a+n+k
                    completed.append((g, -n-k))
                elif name == "output":
                    assert not current
                    report = True
            returns.append(report)
            if returns.popleft():
                assert stop is None and g == completed[-1][0]-completed[-1][1]
                stop = g
        else:
            # Independent audit only. No future samples or source
            # queue states are used in the observer.
            impacts = []
            for k, (g, _, b) in enumerate(heads[n:], n):
                first = (g-tip-n-k)//2
                third = first+2*(1 << (3*k))
                if third > until:
                    break
                if (third if b else first) not in tx.breaks:
                    break
                # Exactly one of the two interrupted rays stops at
                # the inspected depth. Its earlier counterpart at
                # age 2*8**k has already learned that same stop.
                d = tx.breaks[2 << (3*k)][2]
                m = (d+1)//2
                for a, expected in ((first, b), (third, 1-b)):
                    if a+m > until:
                        continue
                    x = a-tip-d
                    def read(t, p):
                        return int(data[t][width-1-(t-tip-p)])
                    assert read(a, x) == 1-expected
                    assert read(a, a-tip) and not any(read(a, i) for i in range(x+1, a-tip))
                    for r in range(m):
                        assert read(a+r, x+r) == 1-expected and read(a+r, a-tip-r)
                    value = read(a+m, x+m)
                    assert value == expected
                    impacts.append(Impact(a, x, a+m, x+m, value))
            return Report(engine, opening, heads, completed, stop, impacts)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=66000)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend, literal=args.literal))
