"""Regenerate the invariant and all route tables from Rule 30.

Reads the two Lean tables when run from a checkout. This script is a
reproduction aid. Lean independently verifies the tables in the kernel.
"""
from research import REPO_ROOT
from pathlib import Path


WIDTH = 16
SIZE = 1 << WIDTH
TOP = SIZE >> 1
LOW = SIZE-1
CLOCK = 11775
NEIGHBOR = 4096


def epoch_command(t):
    j = (11+t) % 15
    return (CLOCK >> j) & 1, (NEIGHBOR >> j) & 1


def step(x, t):
    c, d = epoch_command(t)
    assert c or (x & 1) == d
    return ((2*x+c) ^ (x | (x >> 1))) & LOW


def post(S, t):
    return {step(x | (b << WIDTH), t) for x in S for b in (0, 1)}


def pre(S, t):
    """All words that land in S regardless of the fresh bit at site 17."""
    c, d = epoch_command(t)
    T = set()
    for y in S:
        # 00, 01 and 11 suffice. When site 16 is high, site 17 is masked.
        for pair in (0, 1, 3):
            x = pair
            for i in range(WIDTH-1, 0, -1):
                x = (x << 1) | ((y >> i & 1) ^ bool(x & 3))
            if c ^ bool(x & 3) != y & 1:
                continue
            if not c and x & 1 != d:
                continue
            if not x & TOP and (y ^ TOP) not in S:
                continue
            T.add(x & LOW)
    return T


def good(x, t, v):
    return ((x & 127 == 106) == (t == (5 if v else 13)) and
            (x >> 4 & 15 == 2) == (t == (1 if v else 14)))


def bit(x):
    return x >> 6 & 1


def stable():
    R = {x for x in range(SIZE) if bit(x) == (x >> 8 & 1)}
    while True:
        projected = []
        for v in (0, 1):
            S = {x for x in R if bit(x) != v}
            for t in reversed(range(15)):
                S = {x for x in pre(S, t) if good(x, t, v)}
            projected.append({x & ~64 for x in S if bit(x) == v})
        both = projected[0] & projected[1]
        T = {x for x in R if x & ~64 in both}
        if T == R:
            return R
        R = T


def pack(width, values):
    return hex(sum(v << (width*i) for i, v in enumerate(values)))


def box(S):
    return f'⟨{len(S)},{pack(16, sorted(S))}⟩'


def links(S, T, t):
    words = sorted(T)
    return pack(7, (words.index(step(x | (b << WIDTH), t))
                    for x in sorted(S) for b in (0, 1)))


def edits(S, T, mask):
    words = sorted(T)
    return pack(7, (words.index(x ^ mask) for x in sorted(S)))


def main():
    directory = REPO_ROOT / 'Rule30'
    cycle = (directory / 'QuickLifetimeCycle.lean').read_text()
    switch = (directory / 'QuickLifetimeSwitch.lean').read_text()
    R = stable()
    assert len(R) == 89
    C = [[{(x & ~64) | (v << 6) for x in R}] for v in (0, 1)]
    for v in (0, 1):
        cv = C[v]
        for d in range(15):
            S = cv[-1]
            assert all(good(x, d, v) for x in S)
            assert all(((x & 255) in (45, 234)) == (d == (1 if v else 13)) for x in S)
            T = post(S, d)
            assert links(S, T, d) in cycle
            cv.append(T)
        assert all(box(S) in cycle for S in cv)
        assert cv[-1] <= R
        assert all(bit(x) != v for x in cv[-1])
        assert edits(cv[-1], C[1-v][0], 0) in cycle
        for w in (0, 1):
            assert edits(cv[0], C[w][0], (v ^ w) << 6) in cycle
    assert edits(C[1][1], C[0][1], 128) in switch
    L = C[0][13]
    M = {x ^ 128 for x in L}
    N = post(M, 13)
    assert box(M) in switch and box(N) in switch
    assert edits(L, M, 128) in switch
    assert links(M, N, 13) in switch
    assert links(N, C[0][0], 14) in switch
    print(f'Invariant of {len(R)} words. Both 15-tick routes and both cue switches reproduced.')


if __name__ == '__main__':
    main()
