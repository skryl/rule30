"""Ridge source replay and bounded detector cone.

The actual rank-900 installer and later appointments are mathematical
constructions, much too large for an end-to-end physical simulation.
"""
from argparse import ArgumentParser
from collections import deque
from itertools import product

from research.queue_veto.race.queue_veto_race import PAIRS, replay

BIAS = (-24, -2, -1, 0, -6, -12, -18)


def coded(data):
    return "".join("1"+c for c in data)+"0"


def program(a, b, data):
    if set(data)-set("01"):
        raise ValueError("binary data required")
    payload = "1"*896+"".join(c+str(1-int(c)) for c in coded(data))
    return f"{a}{b}", "1", "1", payload, "11", "11", "11"


def pin_index(j, branch):
    return 900+branch+2*(2*j+1)


def source(a, b, data, i=0, j=0, laps=8):
    """Replay the full generated block and selected raw address numbers."""
    rules = program(a, b, data)
    p, q = a ^ i, b ^ j
    stop = not (p or q)
    branch = p & q
    count = 902+branch+4*len(data)
    extent = 1
    word = deque("1")
    previous = 0
    for k in range(count+laps*7):
        if not word:
            if stop and k == 3:
                return True, 3
            raise AssertionError((k, word))
        if k == 3:
            if stop or extent != 4+branch or word[0] != "1":
                raise AssertionError((k, extent, word))
        if k >= 3:
            if k+4 > 7*len(word):
                raise AssertionError((k, len(word)))
            if k == 3:
                charge = len(word)
            score = 7*charge+BIAS[k % 7]
            if score <= previous:
                raise AssertionError((k, score, previous))
            previous = score
        if 900+branch <= k < count:
            if word[0] != rules[3][k-4-branch]:
                raise AssertionError((k, word[0]))
        head = int(word.popleft()) ^ (i if k == 1 else j if k == 2 else 0)
        written = rules[k % 7] if head else ""
        word.extend(written)
        extent += len(written)
        if k >= 3:
            charge += 1-2*head+written.count("1")-written.count("0")
            if k == 3:
                if extent != count:
                    raise AssertionError((extent, count))
                for n, cell in enumerate(data):
                    if word[pin_index(n, branch)-4] != cell:
                        raise AssertionError((n, cell))
    return False, len(word)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="101")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for (a, b), (i, j) in product(PAIRS, PAIRS):
        halted, value = source(a, b, args.data, i, j)
        name, second, result, _ = replay(a, b, i, j, args.backend, through=861)
        if result[1] != halted:
            raise AssertionError((result, halted))
        print(name, a, b, i, j, second, result, "drain at" if halted else "length", value)
