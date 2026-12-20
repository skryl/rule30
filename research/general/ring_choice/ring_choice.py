"""Broadcast any short word by translating one live cell on blank exteriors.

Find a common schedule using intersections of integer masks. A candidate
schedule is checked against every word, before the requested one is known.
The proof gives unbounded lengths with much looser bounds.
"""
from argparse import ArgumentParser
from math import lcm
from typing import NamedTuple
from research.general.ring_scan.ring_scan import SINGLE, pack, trajectory, passes


class Schedule(NamedTuple):
    ray: int
    spacing: int
    lags: tuple
    cells: tuple

    def aperture(self, copies):
        if copies < 1:
            raise ValueError("Positive copy count required")
        return max(self.ray+self.spacing*copies, self.lags[0])

    def replay(self, word, copies, width=None):
        if len(word) != len(self.lags) or set(word)-{'0', '1'}:
            raise ValueError("Bad message")
        required = self.aperture(copies)
        if width is None:
            width = required
        if width < required:
            raise ValueError("Insufficient width")
        cell = self.cells[int(word, 2)]
        # Position x starts a copy of the origin cone translated x to the east.
        # Its ray i hits the same bit as ray i+x in the untranslated cone.
        positions = [self.ray+cell+self.spacing*j for j in range(copies)]
        row = (1,) + (0,)*(width-1)
        values = ['']*copies
        for lag in self.lags:
            sample = passes(row, lag)
            values = [w+str(sample[i]) for w, i in zip(values, positions)]
        return tuple(values)


def split(columns, need, regions):
    if not need:
        return (), tuple((v & -v).bit_length()-1 for v in regions)
    required = 1 << (need-1)
    for j, (lag, col) in enumerate(columns):
        if len(columns)-j < need:
            break
        children = tuple(x for mask in regions for x in (mask & ~col, mask & col))
        if min(map(int.bit_count, children)) < required:
            continue
        rest = split(columns[j+1:], need-1, children)
        if rest is not None:
            return (lag,) + rest[0], rest[1]
    return None


def search(k, depth):
    if k < 1 or depth < k:
        raise ValueError("Use 1 to depth bits")
    rows = list(trajectory(SINGLE, depth))
    ray = max(len(x.prefix) for x in rows)
    spacing = lcm(*(len(x.period) for x in rows))
    if spacing < 1 << k:
        return None
    columns = [(i, pack(rows[i].read(ray+spacing)[ray:])) for i in range(depth, 1, -1)]
    result = split(columns, k, ((1 << spacing)-1,))
    return Schedule(ray, spacing, *result) if result is not None else None


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('word')
    p.add_argument('--depth', type=int, default=66)
    p.add_argument('--copies', type=int, default=5)
    a = p.parse_args()
    if not a.word or set(a.word)-{'0','1'} or not 1 <= len(a.word) <= a.depth or a.copies < 1:
        p.error("Use a nonempty binary word, at least its length in scans and positive copies")
    s = search(len(a.word), a.depth)
    if not s:
        p.error("No schedule found in this finite scan range")
    print('Fixed rays', s.ray, '+', s.spacing, '* j')
    print('Fixed offsets before 2^d', *s.lags)
    print('Use d at least', s.aperture(a.copies))
    print('Position of one live cell', s.cells[int(a.word, 2)])
    print('Words read from separate rays', *s.replay(a.word, a.copies))


if __name__ == '__main__':
    main()
