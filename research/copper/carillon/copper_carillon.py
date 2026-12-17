"""Four-state stationary listener for chronological eight-phase samples."""
from research.moving_reel.station.moving_reel_station import WORDS, PERIOD, replay, step

FIRST, HOT, SECOND, CLEAR = range(4)


def act(i, b, state):
    phase = i % 8
    if phase == 0:
        return HOT if b else (CLEAR if state == HOT else state)
    if phase == 1:
        return (FIRST, CLEAR, SECOND, HOT)[state]
    if phase == 2:
        return (HOT if b else CLEAR, CLEAR, SECOND, FIRST)[state]
    if phase == 3:
        return (HOT, FIRST, SECOND, CLEAR)[state]
    if phase == 4:
        return (SECOND, FIRST, HOT if b else CLEAR, CLEAR)[state]
    return CLEAR if phase == 6 and state == HOT else state


def table(i, b):
    mapping = [None] * 4
    for state, bits in enumerate(WORDS):
        mapping[WORDS.index(step(bits))] = str(act(i, b, state))
    return "".join(mapping)


def replay_prefix(samples):
    maps = tuple(table(i, b) for i, b in enumerate(samples))
    trace = replay(WORDS[CLEAR], maps)
    seen = set(trace.alarms)
    return trace, tuple(t for t in trace.alarms if t + PERIOD in seen)


def slots(n):
    return tuple(j % 40 in (0, 10, 20, 34) for j in range(n))


if __name__ == "__main__":
    data, events = replay_prefix(slots(80))
    print(data.backend, len(data.triples)-1, events)
    assert events == (266503, 797303)
