"""Complete altered cyclic-tag continuations on the Surf installation.

On a surviving one-bit example, sample all moving heads and masks
through the actual million-tick payload read. On a drain, continue
the moving parser through exhaustion. The stationary trace is
sampled from tick zero through tick 600 for both cases.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import product

from research.general.orbits.orbits import sample
from research.penta.needle.penta_needle import commands
from research.queue_veto.surf.queue_veto_surf import PAIRS, board, program, rank, walk
from research.general.tide_watch.tide_watch import TONE, alarm


def replay(a, b, bit, i=0, j=0, backend="auto"):
    x = board(a, b, str(bit))
    z = raw = int(x.data[::-1], 2)
    rules = program(a, b, str(bit))
    t = 0
    post = None
    probes = {}
    edits = []

    @cache
    def address(k):
        if k < 3:
            return (38, 36, 35)[k]
        s = rank(raw, k)
        if s >= 36:
            return s
        if post is None:
            raise AssertionError("rank needed before second contact")
        return rank(post, k)

    def read(tick, k):
        nonlocal t, z, post
        u = tick+1
        if u < t:
            raise AssertionError("nonmonotone appointment")
        z = walk(z, u-t)
        t = u
        r = address(k)
        key = (u, r+u)
        probes[key] = z >> r & 1
        if k in (1, 2) and u > 9:
            if probes[key] != (a if k == 1 else b):
                raise AssertionError("not the generated bit")
            if (i if k == 1 else j):
                edits.append(key)
                z ^= 1 << r
            if k == 2:
                post = z
        return z >> r & 1

    tape = "1"
    writer = commands(rules, 1, read)
    stamps = []
    for k in range(9):
        step = next(writer, None)
        if not tape:
            if step is not None:
                raise AssertionError("reader continued past drain")
            break
        if step is None:
            raise AssertionError("premature termination")
        index, tick, extent, head, block = step
        expected = int(tape[0]) ^ (i if k == 1 else j if k == 2 else 0)
        if (index, extent, head) != (k, k+len(tape), expected):
            raise AssertionError((step, tape))
        if block != (rules[k % 11] if head else ""):
            raise AssertionError("wrong append")
        stamps.append((tick+1, head))
        tape = tape[1:]+block
    if stamps[:3] != [(1, 1), (17, a ^ i), (65 if a ^ i else 33, b ^ j)]:
        raise AssertionError(stamps)
    if tape and (len(stamps) != 9 or stamps[8][1] != bit):
        raise AssertionError("payload not reached")
    points = sorted(set(probes) | {(n, 6) for n in range(601)})
    name, samples = sample(x, [(*p, 1) for p in points], backend, flips=edits)
    actual = {p: int(c) for p, c in zip(points, samples)}
    if any(v != actual[p] for p, v in probes.items()):
        raise AssertionError("native sample mismatch")
    signal = "".join(str(actual[n, 6]) for n in range(601))
    found = alarm(signal)
    if (found is None) != bool(tape):
        raise AssertionError("wrong alarm")
    if found != next((n for n, c in enumerate(signal) if c != TONE[n % 22]), None):
        raise AssertionError("wrong first deviation")
    return name, stamps, found, len(probes)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for bit, (a, b), (i, j) in product((0, 1), PAIRS, PAIRS):
        name, visits, result, count = replay(a, b, bit, i, j, args.backend)
        print(name, f"inputs={a}{b},{bit}", f"edits={i}{j}",
              f"reads={count}", f"last={visits[-1]}", f"alarm={result}")
