"""Regenerate the finite residual languages in GridRevisitPulse23RestartCheck.

The Lean checker proves these are sufficient directly from the raw Rule 30
update, without trusting this generator. Trit strings run in scan order.
"""

from itertools import product
from os.path import commonprefix

from research.general.grid_revisit.grid_revisit_pulse23_restart import CORE


def cross(trits: str, bit: int) -> str:
    out = []
    for trit in trits:
        bit ^= trit != "0"
        out.append("2" if bit else ("1" if trit == "2" else "0"))
    return "".join(out)


def reachable():
    frontier = ["000000"]
    known = set(frontier)
    for word in frontier:
        for bit in (0, 1):
            following = cross(word, bit)
            if following not in known:
                known.add(following)
                frontier.append(following)
    return known


def lawful(word: str) -> bool:
    return "220" not in word and "01" not in word and "11" not in word


def table():
    indices, edges = {}, {}
    for trit in "012":
        prefix = trit
        family = {word[1:] for word in reachable() if word[0] == trit}
        for ray in range(167):
            current = indices.setdefault(tuple(sorted(family)), len(indices))
            raw = (CORE >> ray) & 1
            bit = raw ^ (sum(t != "0" for t in prefix) % 2)
            words = {cross(word, bit) for word in family}
            extension = commonprefix(sorted(words))
            size = len(extension)
            family = {
                tail[size:] for word in words for suffix in product("012", repeat=size)
                if lawful(tail := word + "".join(suffix))
            }
            prefix = cross(prefix, raw) + extension
            following = indices.setdefault(tuple(sorted(family)), len(indices))
            edges[current, bit] = extension, following
    return indices, edges


def source() -> str:
    indices, edges = table()

    def transition(i, b):
        if (i, b) not in edges:
            return "none"
        group, j = edges[i, b]
        gain = f'digits "{group}"' if group else '[]'
        return f"(some ({gain},{j}))"

    rows = []
    for words, i in indices.items():
        codes = ",".join(str(int(word[::-1], 3)) for word in words)
        rows.append(f"  ⟨[{codes}],{transition(i, 0)},{transition(i, 1)}⟩")
    return "def groups : Machine := [\n" + ",\n".join(rows) + "]"


if __name__ == "__main__":
    print(source())
