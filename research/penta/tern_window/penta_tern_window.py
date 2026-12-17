"""Unedited finite Tern orbit. The west preloads all visits through a cutoff."""
from argparse import ArgumentParser

from research.penta.cord.penta_cord import Schedule, seed, wired
from research.penta.tern.penta_tern import Board, TRANSFER
from research.penta.triad.penta_triad import base, encode


def compile_prefix(board, word, n):
    """Generate the first n visits before initializing the raw row."""
    if n <= 0:
        raise ValueError("duration must be positive")
    pending = list(word)
    commands = []
    for j, r in enumerate(board.shuttle(word, n)):
        commands.extend(p is not None and pending[j] == p for p in board.pins)
        pending.extend(r.children)
    return commands


def replay(board, word, n, backend="auto"):
    """Observe raw cells, then check the equalities against those readings."""
    commands = compile_prefix(board, word, n)
    s, taps, pins, packets = Schedule(), [], [], []
    for j in range(n):
        read, contact = {}, []
        for i in range(len(board.pins)):
            contact.append(s.sample(0, -1))
            if i in board.taps:
                read[board.taps[i]] = s.sample(8, -1)
            s.block += 1
        packets.append(s.sample(0, 0, 8))
        taps.append(read)
        pins.append(contact)
    end = s.sample(0, -1)
    s.block += 1
    initial = seed(commands, s.block, backend)
    assert all(width > 0 for _, _, width in s.events)
    mode, data = wired(initial, s.relative(), backend)
    if len(data) != s.count or data[end] != "0":
        raise ValueError("incorrect cutoff")
    results = []

    for j, contacts in enumerate(pins):
        for i, label in enumerate(board.pins):
            if label is None:
                expect = "0"
            elif j < len(word):
                expect = str(int(word[j] == label))
            else:
                parent, child = divmod(j-len(word), 3)
                expect = data[taps[parent][child, label]]
            if data[contacts[i]] != expect:
                raise ValueError(f"failed supply at visit {j} block {i}")
        p = packets[j]
        packet = int(data[p:p+8][::-1], 2)
        results.append(board.collect([k for k, t in taps[j].items() if data[t] == "1"], packet))
    return mode, results


def example():
    a = base(encode(0, 0, 0))[0]
    b = base(encode(2, 0, 0))[0]
    return Board(TRANSFER, [(False, a), (False, b), (True, b)]), [0, 1, 0, 1]


if __name__ == "__main__":
    parser = ArgumentParser(description="Preload and verify an ordinary finite prefix")
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    board, inputs = example()
    name, out = replay(board, inputs, args.n)
    print(name, len(board.pins)*args.n, "blocks, 0 assignments after startup")
    print("reports", [j for j, r in enumerate(out) if r.alarm])
