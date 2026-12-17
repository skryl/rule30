"""Two raw observations on the Rail path, even at the input boundary.

The appointment phases depend only on arithmetic carried from earlier
contacts, the fixed program and the independent retry numbers. The caller
can supply a read-only measurement callback and retain no sampled history.
"""

from research.compass_queue.overview.compass_queue import encode
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import (
    Hit, Observer, Orbit, Visit, decode, emission,
)
from research.general.rule30.rule30 import Program


def simple(n, channel):
    return 0


def visits(obs, measure, choices=simple):
    """Read two contacts in strictly increasing order per command."""
    q = obs.q
    slot = len(q.data)//obs.size
    base = extension = edge = n = 0
    width = None
    while True:
        j = 3*n
        unit = q.P << j
        turns = extension//2, (extension//4 if extension % 4 == 0 else 0)
        times = []
        for channel, rank, due, half_periods in (
                ("head", j+1, unit, turns[0]), ("late", j+2, 3*unit, turns[1])):
            retry = choices(n, channel)
            phase = base+due+(q.P << rank)*half_periods
            tick, site = obs.appointment(rank, retry, phase)
            times.append((channel, rank, retry, tick, site))
        hits = []
        for channel, rank, retry, tick, site in times:
            bit = int(measure(tick, site, rank))
            if bit not in (0, 1):
                raise ValueError("need one measured bit")
            hits.append(Hit(channel, True, rank, retry, tick, site, bit))

        early, late = hits[0].bit, hits[1].bit
        if width is None:
            answer = decode(early ^ (turns[0] % 2), late ^ (turns[1] % 2))
            if answer is None:
                width = n
                base += unit*extension
                edge += j
                extension = 0
        if width is not None:
            answer = decode(early, late)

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


def replay(p, row, length, choices=simple, flip=None):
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
