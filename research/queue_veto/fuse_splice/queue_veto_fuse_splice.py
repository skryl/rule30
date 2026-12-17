"""Regenerate the finite inverse certificate for all synchronized phase pairs.

This program is a search tool. The Lean kernel verifies the entries
independently. No numerical computation here is trusted by the theorem.
"""

from research import REPO_ROOT
import re
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

from research.compass_queue.flare.compass_queue_flare import bit

MEDIUM = bytes(int(bit(i)) for i in range(143))
MARK = bytes((0, 1, 0))


def bare(p, n):
    return (MEDIUM*(1+(n+142)//143))[p % 143:p % 143+n]


def entry(p, q, n):
    """First disagreement of the high branch with its western medium."""
    word = bytes((1-MEDIUM[q],))+bare(q+1, n-1)
    for i, symbol in enumerate(word):
        if symbol != MEDIUM[(p+i) % 143]:
            return (p+i) % 143, word[i:]
    raise ArithmeticError("insufficient eastern width")


def previous(state, size=300):
    """The last 010 in the known output fixes a high in the input.

    Decode from there to the west, trim the already synchronized
    part, and return the signed displacement in physical sites.
    """
    p, word = state
    output = bare(p-38, 38)+word
    marker = output.rfind(MARK)
    if marker < 1:
        raise ArithmeticError("missing anchor")
    a, b = 1, 0
    reverse = [a]
    for symbol in output[marker-1::-1]:
        a, b = symbol ^ (a | b), a
        reverse.append(a)
    restored = bytes(reversed(reverse))
    q = (p-78) % 143
    off = next((i for i, v in enumerate(restored)
                if v != MEDIUM[(q+i) % 143]), len(restored))
    return ((q+off) % 143, restored[off:off+size]), 39-off


@lru_cache(maxsize=16384)
def shorten(state, target):
    p, word = state
    q, prefix = target

    def enough(width):
        (r, z), _ = previous((p, word[:width]))
        return r == q and z.startswith(prefix)

    lo, hi = 0, len(word)
    if not enough(hi):
        return None
    while hi-lo > 1:
        mid = (lo+hi)//2
        if enough(mid):
            hi = mid
        else:
            lo = mid
    return p, word[:hi]


def cycle(states):
    """Shrink a candidate six-step loop until all widths are stable."""
    widths = [1]*6
    for _ in range(100):
        old = widths.copy()
        for i in reversed(range(6)):
            j = (i+1) % 6
            q, z = states[j]
            item = shorten(states[i], (q, z[:widths[j]]))
            if item is None:
                return None
            widths[i] = len(item[1])
        if old == widths:
            return [(p, w[:m]) for (p, w), m in zip(states, widths)]
    return None


def cycles():
    """Find recurrent prefixes using phase difference 13 as a seed."""
    edges = {}
    for q in range(143):
        state = entry((q+13) % 143, q, 260)
        chain = []
        for _ in range(65):
            if not state[1]:
                break
            chain.append(state)
            if (len(chain) >= 19 and state[0] == chain[-7][0] and
                    state[1][:33] == chain[-7][1][:33]):
                loop = cycle(chain[-6:])
                if loop:
                    edges.update(zip(loop, loop[1:]+loop[:1]))
                    break
            state, _ = previous(state, 260)
    return edges


def graph():
    edges = cycles()
    keys = defaultdict(list)
    for p, word in edges:
        keys[p].append(word)
    seeds = {}
    for gap in range(0, 143, 13):
        for q in range(143):
            p = (q+gap) % 143
            state = entry(p, q, 270)
            chain = []
            for _ in range(140):
                r, word = state
                prefix = next((z for z in keys[r] if word.startswith(z)), None)
                if prefix is not None:
                    break
                chain.append(state)
                state, _ = previous(state, 270)
            else:
                raise ArithmeticError("no cycle at this width")
            target = r, prefix
            for item in reversed(chain):
                key = shorten(item, target)
                if key is None:
                    raise ArithmeticError("inconsistent prefix")
                if key not in edges:
                    edges[key] = target
                    keys[key[0]].append(key[1])
                target = key
            seeds[p, q] = target
    return edges, seeds


def potential(edges, moves):
    values = dict.fromkeys(edges, 0)
    for _ in range(50):
        new = {k: max(0, 26-3*moves[k][1]+values[v]) for k, v in edges.items()}
        if values == new:
            return new
        values = new
    raise ArithmeticError("inverse potential did not converge")


def encode(word):
    return sum(v << i for i, v in enumerate(word))


def chunks(items, width, count):
    for k in range(0, len(items), count):
        yield sum(x << (width*i) for i, x in enumerate(items[k:k+count]))


def generate():
    edges, seeds = graph()
    moves = {k: previous(k) for k in edges}
    credit = potential(edges, moves)
    indices = {k: i for i, k in enumerate(edges)}
    records = []
    for key, target in edges.items():
        p, word = key
        (q, z), d = moves[key]
        assert target[0] == q and z.startswith(target[1])
        extra = z[len(target[1]):]
        record = (p + (len(word) << 8) + ((d+1) << 16) + (credit[key] << 21)
                  + (indices[target] << 30) + (encode(word+extra) << 43))
        if record >= 1 << 235:
            raise ArithmeticError("record overflow")
        records.append(record)
    records.extend([records[0]]*(4800-len(records)))
    offsets = []
    for p in range(143):
        for h in range(11):
            key = seeds[p, (p+13*h) % 143]
            d = (key[0]-p) % 143
            assert d < 16 and d+len(key[1]) <= 184 and 3*d+credit[key] <= 359
            offsets.append(indices[key]*16+d)
    return list(chunks(records, 235, 192)), list(chunks(offsets, 17, 143))


def checked(name):
    source = REPO_ROOT/"Rule30"/f"QueueVetoFuseTrackSplice{name}.lean"
    return [int(z, 16) for z in re.findall(r"\| \d+ => (0x[\da-f]+)", source.read_text())]


if __name__ == "__main__":
    book, cases = generate()
    if book != checked("Book") or cases != checked("Entry"):
        raise SystemExit("certificate mismatch")
    print("All 4,743 transitions and 1,573 phase entries agree with Lean.")
