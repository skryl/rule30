"""A fixed, nearly right-moving observer of the unchanged Queue row.

The movement schedule is independent of the input and the decisions.
The appointment phases and the arithmetic registers are external.
Very large dates are evaluated by checking an exact return of the
whole clipped row, then reducing the date modulo that checked period.
"""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Hit:
    channel: str
    final: bool
    rank: int
    retry: int
    tick: int
    site: int
    bit: int


@dataclass(frozen=True)
class Visit:
    index: int
    hits: tuple[Hit, ...]
    width: int | None
    nominal: int | None
    answer: str | None
    deadline: int


class Observer:
    """Holds at P times successive powers of 2**(largest+2)."""

    def __init__(self, program):
        self.q = Board(0, header(program))
        self.power = max(map(len, program.rules))+2
        self.size = len(program.rules)

    def block(self, k):
        return self.q.P << (self.power*k)

    def count(self, k):
        return 1 << ((self.power-1)*k)

    def site(self, t):
        lag = max(0, (t//self.q.P).bit_length()-1)//self.power
        return t-lag

    def appointment(self, i, copy, phase):
        k = self.q.distance(i)
        if not 0 <= copy <= self.count(k):
            raise ValueError("copy outside block")
        t = self.block(k)+(self.q.P << k)*copy+phase % (self.q.P << (i+1))
        if self.site(t) != t-k:
            raise AssertionError("wrong block")
        return t, t-k


class Orbit:
    """Exact recurrence on all rays at or east of the sampled ray."""

    def __init__(self, row, observer, flip=None):
        if row.right != "0" or (flip is not None and flip[0] < 0):
            raise ValueError("expected a blank eastern tail and nonnegative edit date")
        self.row = row
        self.observer = observer
        self.flip = flip
        self.cache = {}

    def _word(self, k, i):
        key = k, i
        if key not in self.cache:
            end = max(self.row.start+len(self.row.data), 1)
            word = int(cone(self.row, -k, end)[::-1], 2)
            period = self.observer.q.P << (i+1)
            if evolve(word, period) != word:
                raise ValueError("input has no verified return")
            self.cache[key] = word, period
        return self.cache[key]

    def at(self, t, site, i):
        k = t-site
        word, period = self._word(k, i)
        if self.flip is not None:
            when, where = self.flip
            offset = where-when+k
            if when <= t and offset >= 0:
                word = evolve(word, when % period) ^ (1 << offset)
                t -= when
                for _ in range(offset+2):
                    if evolve(word, period) == word:
                        break
                    period *= 2
                else:
                    raise ValueError("no exact return after the edit")
        return evolve(word, t % period) & 1

    def receive(self, i, copy, phase):
        t, s = self.observer.appointment(i, copy, phase)
        return self.at(t, s, i)


def default(n, final, channel):
    return int(final)


def decode(head, late):
    if not head:
        return "1"
    return None if late else "0"


def visits(obs, measure, choices=default):
    """measure(t, site, rank) returns one physical bit, called in time order."""
    q = obs.q
    slot = len(q.data)//obs.size
    base = extension = edge = n = 0
    width = None
    while True:
        j = 3*n
        unit = q.P << j
        target = base if width is not None else base+unit*extension
        hits = []
        packet = {}
        for channel, i, delay in (("head", j+1, unit), ("late", j+2, 3*unit)):
            first, last = (choices(n, b, channel) for b in (False, True))
            if not 0 <= first < last:
                raise ValueError("unordered retries")
            times = [(True, last, target)]
            if width is None:
                times.insert(0, (False, first, base))
            for final, retry, opening in times:
                tick, site = obs.appointment(i, retry, opening+delay)
                bit = int(measure(tick, site, i))
                if bit not in (0, 1):
                    raise ValueError("need one measured bit")
                hits.append(Hit(channel, final, i, retry, tick, site, bit))
                packet[final, channel] = bit

        if width is None:
            answer = decode(packet[False, "head"], packet[False, "late"])
            if answer is None:
                width = n
                base = target
                edge += j
                extension = 0
        if width is not None:
            answer = decode(packet[True, "head"], packet[True, "late"])
        yield Visit(n, tuple(hits), width, base if width is not None else None,
                    answer, obs.block(q.distance(j+2)+1))
        base += unit*{"1": 1, "0": 3, None: 7}[answer]
        if answer == "1":
            start = slot*(n % obs.size)
            payload = 2*int(q.data[start:start+slot][::-1], 2)
            if width is None:
                extension += payload << edge
            else:
                base += q.P*(payload << edge)
            edge += payload.bit_length()
        elif answer is None:
            edge += 3
        n += 1


def emission(obs, visit, channel):
    if visit.width is None or visit.width >= visit.index:
        raise ValueError("select a command beyond the original input")
    hit = next(h for h in visit.hits if h.channel == channel and h.final)
    t = visit.nominal+(obs.q.P << (3*visit.index))*(3 if channel == "late" else 1)
    return t, t-obs.q.distance(hit.rank)


def replay(p, row, length, choices=default, flip=None):
    obs = Observer(p)
    orbit = Orbit(row, obs, flip)
    timeline = visits(obs, orbit.at, choices)
    return [next(timeline) for _ in range(length)]


if __name__ == "__main__":
    p = Program(("0",))
    x = encode(p, "1")
    original = replay(p, x, 3)
    for v in original:
        print(v.index, [(h.tick, h.site, h.bit) for h in v.hits], v.answer or "empty")
    edit = emission(Observer(p), original[-1], "late")
    print("edit", edit, replay(p, x, 3, flip=edit)[-1].answer)
