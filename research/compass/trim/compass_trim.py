"""Logarithmic pass bound and a nonregular three-rule mark language."""
from __future__ import annotations

import argparse
from itertools import product

from research.compass.triad.compass_triad import Program, Table, Tree, encode


EXAMPLE = Program(("0", "100", ""))
BLOCK = ("1000", "0100", "0010")
LETTER = ("100", "010", "001")


def limit(n):
    if n < 0:
        raise ValueError("negative number of ones")
    return max(12, 2*max(0, n.bit_length()-1)+6)


def first(program, mark, word):
    table = Table.compile(program, mark)
    phase, colors = encode((2-mark) % 3, word)
    tree = Tree(table)
    node = tree.build(colors)
    for n in range(limit(len(colors))+1):
        if tree.marks[node]:
            return n
        phase, node = tree.step(phase, node)
    return None


def level(color, depth):
    if color not in range(3) or depth < 0:
        raise ValueError("invalid color or depth")
    colors = str(color)
    for _ in range(depth):
        colors = "".join(BLOCK[int(x)] for x in colors)
    return colors


def tape(n, m):
    return "".join(LETTER[int(x)] for x in level(0, n)+level(1, m))


def generations(n, m):
    """Ordinary binary program execution, one complete pass at a time."""
    word, phase = tape(n, m), 0
    for i in range(limit(word.count("1"))+1):
        start = phase
        appended = []
        hit = False
        for bit in word:
            if bit == "1":
                hit |= phase == 2
                appended.append(EXAMPLE.rules[phase])
            phase = (phase+1) % 3
        yield i, start, len(word), word.count("1"), hit
        if hit or not word:
            break
        word = "".join(appended)


def opposite():
    """Count possible starting symbols in all opposite-increment tests."""
    counts = [0, 0, 0]
    for d, r, s, p, q in product((1, 2), range(3), range(3), range(3), range(3)):
        t = Table((d, 3-d), ((r,), (s,)))
        viable = set()
        for a, b in product((0, 1), repeat=2):
            _, u = t.step(p, (a, b))
            if 2 in u:
                continue
            _, v = t.step(q, u)
            if 2 not in v:
                viable.add(a)
        counts[len(viable)] += 1
    return tuple(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("m", type=int)
    args = parser.parse_args()
    print("legal starting-color counts", dict(enumerate(opposite())))
    print("pass  phase  symbols  ones  marked")
    report = None
    for i, phase, size, ones, marked in generations(args.n, args.m):
        print(f"{i:4}  {phase:5}  {size:7}  {ones:4}  {marked}")
        if marked:
            report = i
    word = tape(args.n, args.m)
    if first(EXAMPLE, 2, word) != report:
        raise AssertionError("binary and compressed calculations differ")
    print("first marked pass", report)
