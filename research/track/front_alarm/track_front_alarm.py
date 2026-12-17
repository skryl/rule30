"""Regenerate the rank certificate and replay the first fixed 010."""
from research.track.front.track_front import bit, potentials, transitions


def ranks():
    graph, _ = transitions()
    states = {u for u, a in enumerate(potentials()) if a >= 16}
    known = {u: 0 for u in states if u//8 == 66}
    while len(known) < len(states):
        new = {}
        for u in states-known.keys():
            edges = graph[u]
            if all(v in known for v, _ in edges):
                new[u] = 1+max(known[v] for v, _ in edges)
        if not new:
            raise AssertionError("committed cycle avoids phase 66")
        known.update(new)
    return known


def word(table):
    return sum(k << (6*u) for u, k in table.items())


def pulse(phase, suffix, distance, tail=""):
    """Replay one launch on a matching station and report its first 010."""
    from research.general.orbits.orbits import sample
    from research.general.rule30.rule30 import Row
    if not 0 <= phase < 143 or not 0 <= suffix < 8:
        raise ValueError("invalid phase or suffix")
    if distance < 15 or (phase-distance) % 13 != 1:
        raise ValueError("station too close or out of phase")
    prefix = str(1-int(bit(phase)))+format(suffix, "03b")[::-1]
    x = Row(prefix+tail, distance, "".join(bit(phase-i-1) for i in range(143)))
    backend, trace = sample(x, [(t, 0, 1) for t in range(2*distance+15)])
    start = "".join(trace).find("010")
    return backend, None if start < 0 else start+2


if __name__ == "__main__":
    table = ranks()
    print(len(table), "committed states, worst case", max(table.values()), "steps")
    print("certificate", hex(word(table)))
