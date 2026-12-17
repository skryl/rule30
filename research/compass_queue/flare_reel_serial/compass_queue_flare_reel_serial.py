"""Write independent generated bits, one at a time, on a Reel run.

At each width the initial row is shared. External edits supply the
serial bits. The ordinary Reel observer receives no controls.
"""

from argparse import ArgumentParser

from research.compass_queue.flare_mill.compass_queue_flare_mill import BEAT, first_end
from research.compass_queue.flare_reel.compass_queue_flare_reel import PROGRAM, Reading, due, install, queries, read, slot
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def point(n, i):
    t = 143*(n+i)
    return t, slot(n, i)+t


def controls(v):
    return [point(len(v), i) for i, b in enumerate(v) if b == "1"]


def reference(v):
    """Set the second letter of each generated pair before it is read."""
    n = len(v)
    phase, tape = 0, "10"*n
    for j in range(4*n+8):
        if 2*n <= j < 4*n and j % 2 == 0:
            assert tape.startswith("00")
            tape = "0"+v[j//2-n]+tape[2:]
        yield phase, tape
        if not tape:
            break
        tape = tape[1:]+(PROGRAM.rules[phase] if tape[0] == "1" else "")
        phase ^= 1


def replay(vector, *, backend="auto"):
    if not binary(vector):
        raise ValueError("expected at least one control bit")
    n = len(vector)
    row = install("10"*n)
    q = queries(n)
    for i in range(n):
        t, x = point(n, i)
        q.extend([(t, x, 1), (t+11, x+11, 1), (t+22, x+22, 1)])
    q.sort()
    runner, bits = sample(row, q, backend, flips=controls(vector))
    d = {(t, x): int(b) for (t, x, _), b in zip(q, bits)}
    clock = "".join(str(d[t, 2]) for t in range(due(n)+46))
    first = first_end(clock, "00")
    events = read(n, d)
    # sample observes each control tick before the requested edit.
    for i, b in enumerate(vector):
        t, x = point(n, i)
        assert d[t, x] == 0
        assert d[t+11, x+11] == 1-int(b)
        assert d[t+22, x+22] == int(b)
        pair = 2*(n+i)
        assert events[pair-1].tick < t < events[pair].tick
        assert events[pair].tape[:2] == "0"+b
        assert events[pair+1].raw == int(b)
    assert [(e.phase, e.tape) for e in events] == list(reference(vector))
    assert first == (None if "1" in vector else due(n))
    beat = (BEAT*(len(clock)//11+1))[:len(clock)]
    assert clock[:first] == beat[:first]
    if first is not None:
        assert first == events[-1].tick and beat[first] == "1"
    return Reading(runner, events, clock, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("vector")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    result = replay(args.vector, backend=args.backend)
    print(result.runner, "10"*len(args.vector))
    print("edits (tick, site)", controls(args.vector))
    print("command tick phase site head tape")
    for j, e in enumerate(result.contacts):
        print(j, e.tick, e.phase, e.site, e.raw, e.tape or "ε")
    print("first 00 at site 2", result.first)
