"""Regenerate and independently check the 13-cell Beat speed certificate.

The Lean proof reads no files. The optional rebuild computes the same
prefix trees by propagating inequalities backward from successor states.
"""

from research import REPO_ROOT
from collections import deque
from pathlib import Path
import re

from research.coupler.beat.coupler_beat import bit, MEDIUM
from research.general.orbits.orbits import sample

WIDTH = 12
SIZE = 1 << WIDTH
FAST = 1024
CAP = 93
SOURCE = REPO_ROOT.joinpath("Rule30") / "CouplerBeatLedger.lean"


def transitions(p, word):
    """All possible (next phase, shift+1, known suffix, suffix width)."""
    target = (MEDIUM | MEDIUM << 80) >> (p+9)
    old = bit(p-2) | bit(p-1) << 1 | (1-bit(p)) << 2 | word << 3
    todo = [(old, WIDTH)]
    while todo:
        x, n = todo.pop()
        y = x ^ ((x >> 1) | (x >> 2))
        mismatch = (y ^ target) & ((2 << n)-1)
        if mismatch:
            j = (mismatch & -mismatch).bit_length()-1
            w = n-j
            yield (p+9+j) % 80, j, (y >> (j+1)) % (1 << w), w
        else:
            if n >= 19:
                raise AssertionError("unexpectedly long matching projection")
            todo.append((x, n+1))
            todo.append((x | (1 << (n+3)), n+1))


def rebuild():
    """Least nonnegative scores satisfying the two drift inequalities."""
    back = [[] for _ in range(SIZE*80)]
    score = [0]*len(back)
    for s in range(len(back)):
        for q, j, a, w in transitions(*divmod(s, SIZE)):
            score[s] = max(score[s], 5*j-8)
            for z in range(a, SIZE, 1 << w):
                back[q*SIZE+z].append((s, j))
    todo = deque(i for i, u in enumerate(score) if u)
    while todo:
        t = todo.popleft()
        for s, j in back[t]:
            u = score[t]+5*j-8
            if u > CAP:
                u = max(FAST, score[t]+11-5*j)
            if u > FAST+41:
                raise AssertionError("the claimed upper bound was exceeded")
            if score[s] < u:
                score[s] = u
                todo.append(s)

    def fold(a, step):
        if step == SIZE:
            return score[a]
        left, right = fold(a, 2*step), fold(a+step, 2*step)
        if isinstance(left, int) and left == right:
            return left
        return left, right

    return [fold(p*SIZE, 1) for p in range(80)]


def read():
    """Parse only the 80 finite trees, independent of the Lean checker."""
    chunks = SOURCE.read_text().split("private def row")[1:]
    rows = []
    for i, chunk in enumerate(chunks):
        if not chunk.startswith(f"{i} : Tree :="):
            raise ValueError("missing row")
        body = chunk.split(":=", 1)[1].split("def ledger", 1)[0]
        tokens = iter(re.findall(r"fork|leaf|[0-9]+", body))

        def tree():
            if next(tokens) == "leaf":
                return int(next(tokens))
            return tree(), tree()

        rows.append(tree())
        if next(tokens, None) is not None:
            raise ValueError("unexpected extra tokens")
    if len(rows) != 80:
        raise ValueError("expected 80 phases")
    return rows


def leaves(tree, prefix=()):
    if isinstance(tree, int):
        yield prefix, tree
    else:
        for b in (0, 1):
            yield from leaves(tree[b], prefix+(b,))


def upper(tree, suffix):
    if isinstance(tree, int):
        return tree
    if not suffix:
        return max(upper(child, ()) for child in tree)
    return upper(tree[int(suffix[0])], suffix[1:])


def valid(v, u, shift):
    if v < FAST:
        return u < FAST and u + 5*shift <= v+3
    return u+6 <= v + 5*shift


def verify(rows):
    """Independently enumerate adaptive branches using scalar Rule 30."""
    def check(p, v, suffix):
        old = (bit(p-2), bit(p-1), 1-bit(p))+suffix
        new = tuple(l ^ (c | r) for l, c, r in zip(old, old[1:], old[2:]))
        for j, b in enumerate(new):
            q = (p+9+j) % 80
            if b != bit(q):
                if valid(v, upper(rows[q], new[j+1:]), j-1):
                    return 1
                break
        if len(suffix) >= 19:
            raise AssertionError((p, suffix, v))
        return 1+sum(check(p, v, suffix+(b,)) for b in (0, 1))

    count = fast = checks = 0
    for p, tree in enumerate(rows):
        for suffix, v in leaves(tree):
            if len(suffix) > WIDTH or not (0 <= v <= CAP or FAST <= v <= FAST+41):
                raise AssertionError((p, v))
            count += 1
            if v >= FAST:
                fast += 1 << (WIDTH-len(suffix))
            checks += check(p, v, suffix)
    return count, fast, checks


def replay(rows, row, distance, ticks, backend="auto"):
    """Compare a finite perturbation of the pure clock with the certificate."""
    left = 1+distance-ticks
    width = 2*ticks+WIDTH+1
    name, actual = sample(row, [(t, left, width) for t in range(ticks+1)], backend)
    out = []
    for t, line in enumerate(actual):
        j = next(j for j, b in enumerate(line) if int(b) != bit(left+j-1+10*t))
        if j+WIDTH >= width:
            raise AssertionError("disagreement outside sample")
        i = left+j-1
        v = upper(rows[(i+10*t) % 80], line[j+1:j+1+WIDTH])
        if out and not valid(out[-1][1], v, i-out[-1][0]):
            raise AssertionError((t, i, v))
        out.append((i, v))
    if out[0][0] != distance:
        raise ValueError("wrong initial mismatch")
    return name, out


if __name__ == "__main__":
    original = read()
    if rebuild() != original:
        raise AssertionError("ledger differs from reconstructed trees")
    print("leaves, fast states, adaptive checks", verify(original))
