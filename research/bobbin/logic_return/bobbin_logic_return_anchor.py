"""Search exact controller cycles by their self-reproducing letters."""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def digits(s):
    return tuple(map(int, s))


def show(w):
    return ''.join(map(str, w))


@lru_cache(maxsize=131072)
def cross(history, letter, backward=False):
    """Process one column. The inverse changes cursors, never the offspring."""
    if not backward:
        return drive(history, (letter,))
    w = (letter,)
    before = []
    for q in history:
        p = (q-w.count(3)) % 5
        before.append(p)
        w = send(p, w).ones
    return tuple(before), w[::-1]


def expand(history, seed, cap, backward=False, pending=()):
    """All stops at the given pending word within the number of letters read."""
    line = list(seed)
    count = 0
    while count <= cap:
        if len(line)-count == len(pending) and tuple(line[count:]) == pending:
            part = tuple(line[:count])
            yield history, part[::-1] if backward else part
        if count == len(line) or len(line) > cap+len(pending):
            return
        history, children = cross(history, line[count], backward)
        line.extend(children)
        count += 1


class Piece(NamedTuple):
    start: tuple[int, ...]
    word: tuple[int, ...]
    end: tuple[int, ...]


def pieces(height, cap, extra=()):
    """All pieces up to cap, allowing an extra prefix on the first piece."""
    if height < 0 or cap < 0:
        raise ValueError('expected nonnegative height and piece cap')
    for s in product(range(5), repeat=height):
        for i in range(5):
            t, result = cross(s, i)
            for j, d in enumerate(result):
                if d != i:
                    continue
                right = next(expand(t, result[j+1:], cap-1), None)
                if right is None:
                    continue
                endpoint, r = right
                for start, l in expand(s, result[:j][::-1], cap-1-len(r), True, extra[::-1]):
                    yield Piece(start, l+(i,)+r, endpoint)


def graph(edges):
    """Only the shortest label per pair is needed for raw phase reachability."""
    table = defaultdict(dict)
    for p, w, q in edges:
        if q not in table[p] or len(w) < len(table[p][q]):
            table[p][q] = w
    return table


def routes(start, steady, first=None):
    """Dijkstra over the retained pieces. Only the initial edge may emit extra."""
    paths = {}
    todo = [(0, start, ())]
    if first is not None:
        todo.clear()
        for q, w in first.get(start, {}).items():
            heappush(todo, (len(w), q, w))
    while todo:
        n, s, w = heappop(todo)
        if s in paths:
            continue
        paths[s] = w
        for t, v in steady.get(s, {}).items():
            if t not in paths:
                heappush(todo, (n+len(v), t, w+v))
    return paths


def solve(start, end, cap=100, extra=()):
    """A miss excludes words of total length at most cap in this one equation."""
    if len(start) != len(end) or any(i not in range(5) for i in start+end+extra):
        raise ValueError('expected equal-length phase histories over 0 through 4')
    h = len(start)
    steady = graph(pieces(h, cap))
    first = graph(pieces(h, cap, extra)) if extra else None
    word = routes(start, steady, first).get(end)
    if word is not None and drive(start, word) != (end, extra+word):
        raise AssertionError('invalid anchor path')
    return word


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--start', type=digits, default=digits('2111'))
    parser.add_argument('--end', type=digits, default=digits('1112'))
    parser.add_argument('--extra', type=digits, default=())
    parser.add_argument('--cap', type=int, default=100)
    args = parser.parse_args()
    w = solve(args.start, args.end, args.cap, args.extra)
    if w is None:
        print(f'No word through length {args.cap}.')
    else:
        print(f'{show(args.start)} -> {show(args.end)}  length={len(w)}  word={show(w)}')


if __name__ == '__main__':
    main()
