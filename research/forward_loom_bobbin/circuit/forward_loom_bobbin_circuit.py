"""Compile and replay small two-input NAND circuits in the Bobbin source.

This finite synthesis uses the write-phase action from the general
proof. It searches a smaller set of phase histories and can miss a
solution. The full tape is the same on all four inputs except for two
X/Y swaps. No gate or readout is inserted while the source runs.
"""
from argparse import ArgumentParser
from collections import deque
from functools import lru_cache
from heapq import heappop, heappush
from itertools import product
from random import Random
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE, P, Y
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import count, load, send

NAND = ((0, 1),)
XOR = ((0, 1), (0, 2), (1, 2), (3, 4))
INPUTS = tuple(product(range(2), repeat=2))


def circuit(x, y, gates):
    values = [x, y]
    for a, b in gates:
        if not 0 <= a < len(values) or not 0 <= b < len(values):
            raise ValueError("gate input is unavailable")
        values.append(1-values[a]*values[b])
    return tuple(values)


def phase_path(values):
    """One data bit, then a restoring phase 0 or 3, through the last bit."""
    return (0,)+tuple(i for b in values for i in (b, 3*b))[:-1]


def act(path, digits):
    """Action of a FIFO word on a vector of entering write positions."""
    out = []
    for p in path:
        out.append((p+digits.count('3')) % 5)
        digits = section(digits, p)
    return tuple(out)


# Between successive threes each symbol sees the same write position.
TRANSLATE = tuple(str.maketrans({
    str(i): ''.join(map(str, send(p, (i,)).ones)) for i in (0, 1, 2, 4)
}) for p in range(5))


def section(digits, p):
    return ''.join(chunk.translate(TRANSLATE[(p+i) % 5])
                   for i, chunk in enumerate(digits.split('3')))


def _neg(delta):
    return tuple((-x) % 5 for x in delta)


def _effect(word, paths, i):
    """Translations at depth i and one level farther, on four histories."""
    out = []
    for path in paths:
        w = word
        for p in path[:i]:
            w = section(w, p)
        out.append((w.count('3') % 5,
                    tuple(section(w, p).count('3') % 5 for p in range(5))))
    return tuple(out)


def _compose(f, g):
    return tuple(((a+b) % 5, tuple((u[p]+v[(p+a) % 5]) % 5 for p in range(5)))
                 for (a, u), (b, v) in zip(f, g))


def _routes(generators, paths, i):
    """Shortest available positive word for each of at most 5^4 shifts."""
    images = {}
    shortest = {}
    for word in generators:
        img = images[word] = _effect(word, paths, i)
        shortest.setdefault(tuple(e[0] for e in img), word)
    zero = (0,)*len(paths)
    routes = {zero: ''}
    images[''] = tuple((0, (0,)*5) for _ in paths)
    heap = [(0, '', zero)]
    while heap:
        length, w, a = heappop(heap)
        if routes[a] != w:
            continue
        for b, v in shortest.items():
            key = tuple((x+y) % 5 for x, y in zip(a, b))
            if key not in routes or length+len(v) < len(routes[key]):
                routes[key] = w+v
                images[w+v] = _compose(images[w], images[v])
                heappush(heap, (length+len(v), w+v, key))
    return routes, images


def _next(generators, paths, i, routes, images, width):
    """Keep short loops that fix all coordinates solved so far."""
    idx = tuple(range(len(paths)))
    p = tuple(path[i] for path in paths)
    delta = {w: tuple(z[0] for z in images[w]) for w in generators}
    tail = {}
    for a in routes:
        v = routes[_neg(a)]
        tail[a] = v, tuple(images[v][j][1][(p[j]+a[j]) % 5] for j in idx)
    candidates = {}
    for a, u in routes.items():
        at = tuple((p[j]+a[j]) % 5 for j in idx)
        left = tuple(images[u][j][1][p[j]] for j in idx)
        for w in generators:
            g = delta[w]
            v, right = tail[tuple((a[j]+g[j]) % 5 for j in idx)]
            effect = tuple((left[j]+images[w][j][1][at[j]]+right[j]) % 5 for j in idx)
            cost = len(u)+len(w)+len(v)
            best = candidates.setdefault(effect, [])
            if len(best) < 4 or cost < best[-1][0]:
                word = u+w+v
                if all(word != old for _, old in best):
                    best.append((cost, word))
                    best.sort()
                    del best[4:]
    preferred = sorted((v[0][0], v[0][1], d) for d, v in candidates.items())
    others = sorted(pair for v in candidates.values() for pair in v[1:])
    keep = [w for _, w, _ in preferred[:width]]+[w for _, w in others[:width//2]]
    span = {(0,)*len(paths)}
    for _, w, d in preferred:
        if d not in span:
            if w not in keep:
                keep.append(w)
            for _ in range(4):
                span |= {tuple((x+y) % 5 for x, y in zip(a, d)) for a in span}
    # Retain some alternate words. Equal effects here may split later.
    order = sorted(candidates)
    for d in Random(17).sample(order, min(len(order), width//4)):
        w = candidates[d][-1][1]
        if w not in keep:
            keep.append(w)
    return sorted(keep, key=lambda w: (len(w), w))


@lru_cache(maxsize=4)
def synthesize(gates=XOR, width=70):
    """Produce one shared suffix for all four assignments."""
    paths = [phase_path(circuit(x, y, gates)) for x, y in INPUTS]
    current = tuple(act(p[:-1], f'033{y}{2+x}') for p, (x, y) in zip(paths, INPUTS))
    target = tuple(p[1:] for p in paths)
    pool = list('01234')
    suffix = ''
    for i in range(len(target[0])):
        routes, images = _routes(pool, target, i)
        goal = tuple((b[i]-a[i]) % 5 for a, b in zip(current, target))
        if goal not in routes:
            raise ValueError(f"short-word search stalled at coordinate {i}")
        word = routes[goal]
        suffix += word
        current = tuple(act(a, word) for a in current)
        if any(a[:i+1] != b[:i+1] for a, b in zip(current, target)):
            raise AssertionError("an earlier coordinate changed")
        if i+1 < len(target[0]):
            pool = _next(pool, target, i, routes, images, width)
    return suffix


def choices(x, y, suffix):
    """Only X/Y block positions 11, 12 and 14, 15 depend on inputs."""
    if (x, y) not in INPUTS or any(c not in '01234' for c in suffix):
        raise ValueError("expected two bits and a residue word")
    u = f'00010001100{1-y}{y}0{1-x}{x}'
    q = 2
    for c in suffix:
        zeros = (int(c)-1-q) % 5
        u += '0'*zeros+'1'
        q = (q+zeros) % 5
    u += '0'*((-q) % 5)
    if count(u) != (0, tuple(map(int, f'033{y}{2+x}'+suffix))):
        raise AssertionError("X/Y compilation")
    return u


class Report(NamedTuple):
    command: int
    phase: int
    head: str
    appendant: str


def replay(tape, reports, swap=None):
    """Execute raw commands, grouping by the tape lengths that actually arise.

    The optional diagnostic exchanges P and Y at one report. It is
    separate from the normal operation of the compiled circuit.
    """
    queue = deque(tape)
    out = []
    t = 0
    for generation in range(4+2*reports):
        if not queue:
            break
        observe = generation >= 4 and generation % 2 == 0
        for j in range(len(queue)):
            bit = queue.popleft()
            add = TABLE[t % 5] if bit == '1' else ''
            if observe and j == 0:
                if swap == len(out):
                    add = Y if add == P else P
                out.append(Report(t, t % 5, bit, add))
                if len(out) == reports:
                    return out
            queue.extend(add)
            t += 1
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--nand', action='store_true')
    parser.add_argument('--swap', type=int)
    args = parser.parse_args()
    gates = NAND if args.nand else XOR
    suffix = synthesize(gates)
    print('fixed suffix length', len(suffix))
    for x, y in INPUTS:
        tape = load(choices(x, y, suffix))
        seen = replay(tape, len(gates)+2, args.swap)
        print(x, y, 'initial symbols', len(tape))
        for row in seen:
            print(' ', row)
        if args.swap is None:
            expected = [Y if b else P for b in circuit(x, y, gates)]
            if [r.appendant for r in seen] != expected:
                raise AssertionError("raw report mismatch")


if __name__ == '__main__':
    main()
