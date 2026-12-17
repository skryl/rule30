"""Exact stacked FIFO for the original five-rule cyclic tag source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import TABLE, State, load, scan, send, steer


class Queue(NamedTuple):
    phases: tuple[int, ...]
    data: tuple[int, ...]


def stack(depth, state):
    if depth < 1:
        raise ValueError("a stack needs a positive number of generations")
    phases, data = [], []
    for _ in range(depth):
        phases.append(state.write)
        data.extend(state.ones)
        state = send(*state)
    return Queue(tuple(phases), tuple(data))


def recover(z):
    """At most one FIFO can produce z. Check successive candidate lengths."""
    if not z.phases:
        raise ValueError("empty phase sequence")
    for i in range(len(z.data)+1):
        s = State(z.phases[0], z.data[:i])
        if stack(len(z.phases), s) == z:
            return s
    return None


def cascade(phases, word):
    updated = []
    for p in phases:
        q, word = send(p, word)
        updated.append(q)
    return Queue(tuple(updated), word)


def step(z):
    if not z.data:
        return z
    p, emitted = cascade(z.phases, z.data[:1])
    return Queue(p, z.data[1:]+emitted)


CARDS = ((3, 0, 1, 4, 4), (3, 0, 4, 1, 4))


def codebook():
    labels = {}
    for p in range(5):
        for q in range(5):
            for b, card in enumerate(CARDS):
                _, block = cascade((p, q), card)
                mark = block[:4]
                assert len(mark) == 4 and mark not in labels
                labels[mark] = (p, q, b)
    return labels


def page(bits):
    """Read the labels from four literal binary generations."""
    if set(bits)-set("01"):
        raise ValueError("expected bits")
    word = tuple(r for b in bits for r in CARDS[int(b)])
    data = load(steer(0, word))
    t = 0
    for i in range(4):
        if i == 2:
            assert scan(t, data) == State(0, word)
        t, data = t+len(data), "".join(TABLE[(t+j) % 5] for j, b in enumerate(data) if b == "1")
    row = scan(t, data).ones
    lookup = codebook()
    k = 0
    for b in bits:
        p, q, a = lookup[row[k:k+4]]
        assert a == int(b)
        _, child = cascade((p, q), CARDS[a])
        assert row[k:k+len(child)] == child
        yield p, q, a, child
        k += len(child)
    assert k == len(row)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    for i, (p, q, bit, child) in enumerate(page(parser.parse_args().bits)):
        print(f"{i:4d}  {p}{q}  {bit}  {''.join(map(str, child))}")
