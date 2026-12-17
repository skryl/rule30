"""Alternating four-letter relays on one eight-rule cyclic tag source."""
from argparse import ArgumentParser
from collections import deque
from typing import NamedTuple


class Row(NamedTuple):
    clock: int
    phase: int
    word: str


def symbol(side, z):
    i = 2*side + 4*(z >> 1) + z % 2
    return '0'*i + '1' + '0'*(7-i)


def packet(side, q, w):
    return ''.join(symbol(side, z) for z in w) + '0000'*q


def program(machine):
    return tuple(packet(1-(i//2) % 2, *machine[(i//2) % 2][2*(i//4)+i % 2])
                 for i in range(8))


def walk(table, q, w):
    out = []
    for z in w:
        h, children = table[z]
        out.extend(y ^ (2*q) for y in children)
        q ^= h
    return q, tuple(out)


def sweep(rules, row):
    """Literal charge and appends of one binary source sweep."""
    queue = deque(row.word)
    t, p = row.clock, row.phase
    for _ in range(len(queue)):
        if queue.popleft() == '1':
            queue.extend(rules[p])
        t += 1
        p = (p+1) % 8
    return Row(t, p, ''.join(queue))


def decode(side, row):
    """Each high is identified from its actual command phase."""
    w = []
    for j, bit in enumerate(row.word):
        if bit == '1':
            phase = (row.phase+j) % 8
            if phase//2 % 2 != side:
                raise AssertionError("wrong active table")
            w.append(2*(phase//4)+phase % 2)
    return ((row.phase+len(row.word)) % 8)//4, tuple(w)


def history(machine, q, w, sweeps, side=0):
    row = Row(0, 0, packet(side, q, w))
    rules = program(machine)
    for k in range(sweeps+1):
        if decode(side, row) != (q, w):
            raise AssertionError("decoded trajectory disagrees")
        yield row, q, w
        if k == sweeps:
            return
        nxt = sweep(rules, row)
        table = machine[side]
        literal = ''.join(packet(1-side, *table[z]) for z in w)
        if nxt.phase != 4*q or nxt.word != literal:
            raise AssertionError("full phase or queue disagrees")
        q, w = walk(table, q, w)
        row, side = nxt, 1-side


GROW = tuple((int(z == 3), (z, 1, 3) + ((0,) if z == 3 else ())) for z in range(4))
MACHINE = GROW, GROW


def charge(w):
    return 24*len(w)+12*w.count(3)


def target(side, prefix):
    return charge(prefix)+5+2*side


def intervene(row, side):
    """Erase one generated 11 and locate its right neighbor's first descendant."""
    q, w = decode(side, row)
    i = next(i for i in range(len(w)-1) if w[i:i+2] == (3, 1))
    j = [i for i, bit in enumerate(row.word) if bit == '1'][i]
    other = row._replace(word=row.word[:j]+'0'+row.word[j+1:])
    if decode(side, other) != (q, w[:i]+w[i+1:]):
        raise AssertionError("erasure changed other letters")
    rules = program(MACHINE)
    actual = sweep(rules, row)
    edited = sweep(rules, other)
    if actual.word[target(1-side, w[:i])] != '1':
        raise AssertionError("active high missing")
    pin, lead = walk(GROW, q, w[:i])
    _, full = walk(GROW, q, w[:i+1])
    native = sweep(rules, actual)
    altered = sweep(rules, edited)
    baseline = native.word[target(side, full)]
    replacement = altered.word[target(side, lead)]
    if (baseline, replacement) != (str(1-pin), str(pin)):
        raise AssertionError("failed causal reversal")
    return j, baseline, replacement


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('letters', nargs='?', default='3102')
    parser.add_argument('--sweeps', type=int, default=6)
    args = parser.parse_args()
    w = tuple(map(int, args.letters))
    if not w or max(w) > 3:
        raise ValueError("nonempty word over 0,1,2,3 needed")
    for k, (row, q, cells) in enumerate(history(MACHINE, 0, w, args.sweeps)):
        edit = intervene(row, k % 2) if k >= 3 else None
        print(k, row.clock, 'phase', row.phase, 'cells', len(cells), 'carry', q,
              'active', cells.count(3), 'edit', edit)


if __name__ == '__main__':
    main()
