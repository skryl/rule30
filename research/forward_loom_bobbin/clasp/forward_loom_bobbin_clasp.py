"""Find exact four-sweep Spool inverses and their possible fifth cursors.

Enumerate crossing letters, never whole candidate reserves. A final
crossing may end at any partial consumption with exit 4444. Earlier
crossings must end at a balanced prefix. A backwards shortest-path
search assembles one word for each reachable pair of fringes.
"""
from collections import defaultdict, deque
from functools import cache
from heapq import heappop, heappush
from typing import NamedTuple

from research.forward_loom_bobbin.clone.forward_loom_bobbin_clone import alphabet
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.forward_loom_bobbin.seal.forward_loom_bobbin_seal import retreat
from research.forward_loom_bobbin.wrap.forward_loom_bobbin_wrap import HIGH, PULSE, crossings


class Piece(NamedTuple):
    entry: tuple
    debt: tuple
    stem: tuple


def pieces():
    ends = []
    balanced = defaultdict(list)
    for p, r, a, q, b in crossings(4):
        word = [r]
        debt = deque(b)
        while True:
            if q == HIGH:
                ends.append((Piece(p, a, tuple(word)), tuple(debt)))
            if not debt:
                balanced[q].append(Piece(p, a, tuple(word)))
                break
            if alphabet(q).issuperset(debt):
                break
            digit = debt.popleft()
            q, y = drive(q, (digit,))
            word.append(digit)
            debt.extend(y)
    return ends, balanced


@cache
def predecessors(p, a):
    """Back up to an empty suffix or the actual 4343 entrance."""
    starts = []
    word = deque()
    debt = deque(a)
    seen = set()
    while True:
        if p == PULSE:
            starts.append((tuple(word), tuple(debt)))
        if not debt:
            return starts, (p, tuple(word))
        key = p, tuple(debt)
        if key in seen or alphabet(p).issuperset(debt):
            raise AssertionError("this relevant backwards trace did not drain")
        seen.add(key)
        digit = debt.pop()
        p, x = retreat(p, (digit,))
        debt.extendleft(reversed(x))
        word.appendleft(digit)


def search(end, balanced):
    results = {}
    best = {}
    queue = []

    def offer(piece, suffix):
        starts, (p, lead) = predecessors(piece.entry, piece.debt)
        tail = piece.stem+suffix
        for word, x in starts:
            candidate = word+tail
            if x not in results or len(candidate) < len(results[x]):
                results[x] = candidate
        length = len(lead)+len(tail)
        if p not in best or length < best[p]:
            best[p] = length
            heappush(queue, (length, p, lead+tail))

    offer(end, ())
    while queue:
        length, q, tail = heappop(queue)
        if length == best[q]:
            for piece in balanced[q]:
                offer(piece, tail)
    return results, set(best)


def witnesses():
    ends, balanced = pieces()
    candidates = {}
    sources = set()
    for end, y in ends:
        choices, phases = search(end, balanced)
        sources.update(phases)
        for x, w in choices.items():
            if drive(PULSE, w) != (HIGH, x+w+y):
                raise AssertionError("invalid self-occurrence")
            if send(4, x).write not in (0, 2) or send(4, y).write != 2:
                raise AssertionError("unknown fringe phases")
            if (x, y) not in candidates or len(w) < len(candidates[x, y]):
                candidates[x, y] = w
    return candidates, sources


def examples(candidates):
    """One shortest computed witness for each attainable fifth cursor."""
    output = {}
    for (x, y), w in candidates.items():
        cursor = send(4, x+w+y).write
        if cursor not in output or len(w) < len(output[cursor][1]):
            output[cursor] = x, w, y
    return output


if __name__ == "__main__":
    candidates, sources = witnesses()
    print(f"{len(sources)} predecessor phase lists, {len(candidates)} fringe pairs")
    for cursor, (x, w, y) in sorted(examples(candidates).items()):
        print(f"4343 → 4444, lengths {len(x)} + {len(w)} + {len(y)}, "
              f"next cursor {cursor}")
