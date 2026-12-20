"""Reconstruct the positive certificates for exact elementary coarse graining.

The small search uses all four de Bruijn vertices and both output letters.
The sixteen negative cases need the proof in Rule30/CoarseSixteen.lean.
"""

from collections import Counter, deque
from itertools import product
from pathlib import Path
import re

from research import REPO_ROOT


def successors(rule, vertices, output):
    """Read from west to east, remembering two consecutive preimage bits."""
    return frozenset(
        triple & 3
        for triple in range(8)
        if triple >> 1 in vertices and (rule >> triple) & 1 == output
    )


def forbidden(rule):
    """Find the shortest missing output word, with zero first on ties."""
    queue = deque([(frozenset(range(4)), "")])
    seen = set()
    while queue:
        states, word = queue.popleft()
        if not states:
            return word
        if states in seen:
            continue
        seen.add(states)
        for letter in range(2):
            queue.append((successors(rule, states, letter), word + str(letter)))
    return None


def jump(rule):
    """Return the two-tick rule on alternate sites, if the other sites cancel."""
    table = {}

    def tick(a, b, c):
        return (rule >> (4 * a + 2 * b + c)) & 1

    for a, b, c, d, e in product(range(2), repeat=5):
        key = 4 * a + 2 * c + e
        value = tick(tick(a, b, c), tick(b, c, d), tick(c, d, e))
        if table.setdefault(key, value) != value:
            return None
    return sum(v << i for i, v in table.items())


def exceptional():
    """Evaluate all eight choices of exceptional corner, with both orientations."""
    rules = set()
    for u, v, const, reflected in product(range(2), repeat=4):
        rule = 0
        for a, b, c in product(range(2), repeat=3):
            west, east = (c, a) if reflected else (a, c)
            bit = west ^ const ^ ((b == u) and (east == v))
            rule |= bit << (4 * a + 2 * b + c)
        rules.add(rule)
    return rules


def certificates():
    """Return the east-to-west words used by Lean, padded to width at least two."""
    words = []
    for rule in range(256):
        w = forbidden(rule)
        words.append(w[::-1].ljust(2, "0") if w else "")
    return words


def check():
    words = certificates()
    source = Path(REPO_ROOT, "Rule30", "CoarseCheck.lean").read_text()
    values = [""] + [
        "".join("1" if b == "true" else "0" for b in digits.split(","))
        for digits in re.findall(r"^  \[([a-z,]+)\]", source, re.M)
    ]
    codes = source.split("def codes : List Nat := [", 1)[1].split("]", 1)[0]
    if [values[int(i)] for i in codes.split(",")] != words:
        raise ValueError("Reconstructed words disagree with CoarseCheck.lean")
    rigid = exceptional()
    counts = Counter()
    for rule, word in enumerate(words):
        if word:
            counts["missing"] += 1
        elif jump(rule) is not None:
            counts["skip"] += 1
        elif rule in rigid:
            counts["rigid"] += 1
        else:
            raise ValueError(f"Unclassified rule {rule}")
    return counts


if __name__ == "__main__":
    print(dict(check()))
    print("Rigid by theorem", *sorted(exceptional()))
    print("Longest witnesses (west to east)")
    for rule in range(256):
        word = forbidden(rule)
        if word and len(word) == 9:
            print(rule, word)
