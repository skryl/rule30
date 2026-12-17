"""Classify the first Flare discrepancy into waiting and committed states."""
from research.queue_veto.fuse_history.queue_veto_fuse_history import transitions, pack, bit


def potentials():
    graph, jumps = transitions()
    # A committed front has a bounded correction to its half-speed travel.
    # Saturate the least upper bounds, dropping states exceeding 15.
    score = [0]*len(graph)
    for u in jumps:
        score[u] = 16
    while True:
        old = score.copy()
        for u, edges in enumerate(graph):
            score[u] = max(score[u], *(16 if score[v] == 16 else
                                       min(16, score[v]+1+2*d) for v, d in edges))
        if old == score:
            break
    # Bound retreat on paths that have not yet entered the committed set.
    past = [0]*len(graph)
    while True:
        old = past.copy()
        for u, edges in enumerate(graph):
            if score[u] < 16:
                continue
            for v, d in edges:
                if score[v] == 16:
                    past[v] = max(past[v], past[u]-d)
                    if past[v] > 13:
                        raise AssertionError("waiting bound exceeded")
        if old == past:
            break
    return [past[u] if k == 16 else 31-k for u, k in enumerate(score)]


def flight(phase, suffix, distance, tail=""):
    """Put a selected disagreement east of zero, read every clock comparison."""
    from research.general.orbits.orbits import sample
    from research.general.rule30.rule30 import Row
    if not 0 <= phase < 143 or not 0 <= suffix < 8 or distance < 14:
        raise ValueError("invalid phase, three-bit suffix or initial margin")
    prefix = str(1-int(bit(phase)))+format(suffix, "03b")[::-1]
    x = Row(prefix+tail, distance, "".join(bit(phase-i-1) for i in range(143)))
    backend, trace = sample(x, [(t, 0, 1) for t in range(2*distance+16)])
    mismatch = next((i for i in range(11, len(trace)) if trace[i] != trace[i-11]), None)
    return backend, mismatch


if __name__ == "__main__":
    data = potentials()
    print("committed states", sum(k >= 16 for k in data))
    print("certificate", hex(pack(data)))
