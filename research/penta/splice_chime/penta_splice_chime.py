"""An every-tick five-cell walker for repeating OR and NOR operations."""
from argparse import ArgumentParser

from research.penta.splice.penta_splice import seed
from research.penta.splice_bell.penta_splice_bell import pair

MOVE = 0x2504224D


def sense(row, j):
    """Inspect a packed row at the current index. No tick or source input."""
    v = (row >> j) & 31
    event = None if v != 24 else ((row >> (j-4)) & 1, (row >> (j+9)) & 1)
    return j-((MOVE >> v) & 1), event


def trial(n):
    if n < 0:
        raise ValueError("negative number of misses")
    return [(0, 0), (0, 0), (1, 0)]*n+[(0, 1), (0, 0), (1, 0)]


def table(program, stop=True):
    rules = []
    for p, b in program:
        for d in [1, 0]:
            c = d | b
            rules.append("" if stop and p and c else pair(c ^ (1-p)))
    return rules


def capture(program, d, rounds, flip=None, backend="auto", east=""):
    """Raw Rule 30. A finite prefix of the western tape covers this replay."""
    if not program or rounds < 1:
        raise ValueError("need a period and positive operation count")
    if flip is not None and not 0 <= flip < rounds:
        raise ValueError("diagnostic outside the replay")
    block = [program[i % len(program)] for i in range(rounds+1)]
    x = seed(block, d, backend, east)
    a = int(x.data[::-1], 2)
    j = -9-x.start
    trace = []
    heads = []
    for t in range(65*rounds):
        i, s = divmod(t, 65)
        if s < 2:
            heads.append((a >> (7-s-27*i-x.start)) & 1)
        if s == 13 and flip == i:
            a ^= 1 << (-4-27*i-x.start)
        assert j-4 >= t
        cursor = j+x.start
        hit = (a >> (j-4)) & 16383 == 12679
        j, event = sense(a, j)
        assert hit == (event == (1, 1))
        if event is not None:
            trace.append((t, cursor, *event))
        a = (a << 1) ^ (a | (a >> 1))
    return trace, heads


def verify(program, d, rounds, backend="auto", east=""):
    """Run two ordinary cyclic tag systems and compare all physical heads."""
    trace, heads = capture(program, d, rounds, backend=backend, east=east)
    assert len(trace) == rounds
    assert len(heads) == 2*rounds
    first = None
    for k, (t, cursor, p, c) in enumerate(trace):
        mode, b = program[k % len(program)]
        assert (t, cursor) == (65*k+13, -13-27*k)
        assert (p, c) == (mode, heads[2*k] | b)
        if p and c and first is None:
            first = k
    for stop in [False, True]:
        rules = table(program, stop)
        tape = pair(d)
        end = None
        for i, head in enumerate(heads):
            assert tape and int(tape[0]) == head
            if i % 2 == 0:
                assert tape == pair(head)
            tape = tape[1:]+(rules[i % len(rules)] if head else "")
            if not tape:
                end = i+1
                break
        assert end == (2*(first+1) if stop and first is not None else None)
    return trace, heads


def compare(n, retries, backend="auto"):
    if retries < 1:
        raise ValueError("need a positive report count")
    rounds = 3*(n+retries)
    program = trial(n)
    ordinary = [(0, 0), (0, 0), (1, 0)]
    quiet, _ = verify(ordinary, 0, rounds, backend)
    assert not any(p and c for _, _, p, c in quiet)
    trace, heads = verify(program, 0, rounds, backend)
    edited = capture(ordinary, 0, rounds, flip=3*n, backend=backend)
    assert edited == (trace, heads)
    probes = [(t, j, c) for t, j, p, c in trace if p]
    assert probes == [(65*(3*k+2)+13, -13-27*(3*k+2), int(k >= n))
                      for k in range(n+retries)]
    return probes


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--misses", type=int, default=4)
    parser.add_argument("--reports", type=int, default=5)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    events = compare(args.misses, args.reports, args.backend)
    print("   tick   cursor   test")
    for t, j, c in events:
        print(f"{t:7} {j:8}   {'hit' if c else 'miss'}")
    print(f"Draining CTS first empty at step {6*(args.misses+1)}")
    print("Regenerating CTS retains both literal heads on every trial")
    print("One generated-wire flip on the silent run gives identical reports and heads")


if __name__ == "__main__":
    main()
