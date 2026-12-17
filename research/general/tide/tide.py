"""Autonomous shortening, repeated NOR and a remote read on period 21.

The compact register is an observer of one Rule 30 row. All reference
checks below sample exact ordinary light cones, with no interventions.
"""
from __future__ import annotations

from research import REPO_ROOT
import argparse
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import subprocess

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

STRIPE = 0x3882A6FAC39
PREPARE = REPO_ROOT.joinpath("tide_seed")


def ink(u: int) -> int:
    return STRIPE >> (u % 42) & 1


def plate(t: int, j: int) -> int:
    return ink(10*j-t)


def board(start: int, bits: str) -> Row:
    left = ''.join(str(plate(0, start-1-i)) for i in range(21))
    return Row(binary(bits), start, left, '0')


def install(site: int, payload: str) -> Row:
    return board(site, str(1-plate(0, site))+binary(payload)+'1')


def inverse(n: int) -> str:
    """Scalar reference preparation. Pull one output back at a time."""
    if n < 0:
        raise ValueError("negative reader index")
    ticks = 42*n+24
    bits = [1]
    for k in range(ticks):
        bits.extend(plate(ticks-k, -1-24*k-i) for i in range(1, 24))
        a = b = 0
        for j, y in enumerate(bits):
            a, b = y ^ (a | b), a
            bits[j] = a
    return ''.join(map(str, reversed(bits)))


@lru_cache(maxsize=4)
def prefix(n: int) -> str:
    if n < 0:
        raise ValueError("negative reader index")
    if not PREPARE.is_file():
        return inverse(n)
    p = subprocess.run([PREPARE], input=f"{n}\n", capture_output=True,
                       text=True, check=True)
    result = binary(p.stdout.strip())
    if len(result) != 1+23*(42*n+24):
        raise ValueError("incomplete preparation")
    return result


def reader(n: int, bit: int, payload: str = "", shift: int = 0) -> Row:
    if bit not in (0, 1):
        raise ValueError("reader argument must be a bit")
    t = 42*n+24
    return board(21*shift-1-24*t, prefix(n)+'0'*(2*t+1)+str(bit)+binary(payload)+'1')


# At most 24 bits of a freshly updated word can agree with the plate.
# Keep one extra bit to locate the first difference.
LOW = tuple(sum(ink(u+10*k) << k for k in range(25)) for u in range(42))


@dataclass(frozen=True)
class Word:
    t: int
    j: int
    width: int
    bits: int

    @classmethod
    def read(cls, row: Row) -> Word:
        if row.right != '0' or not row.data.endswith('1'):
            raise ValueError("expected a blank exterior and a final one")
        if any(row[row.start-i] != plate(0, row.start-i) for i in range(1, 22)):
            raise ValueError("bad left phase")
        end = row.start+len(row.data)
        j = next(k for k in range(row.start, end+6) if row[k] != plate(0, k))
        return cls(0, j, end+6-j, int('0'+row.data[j-row.start:][::-1], 2))

    @property
    def phase(self) -> int:
        return (10*self.j-self.t) % 42

    @property
    def gate(self) -> bool:
        u = self.phase
        return bool(ink(u-10) and not ink(u) and ink(u+10))

    @property
    def nor(self) -> int:
        return int((self.bits & 6) == 0)

    def at(self, i: int) -> int:
        if i < self.j:
            return plate(self.t, i)
        return self.bits >> (i-self.j) & 1

    def next(self) -> Word:
        u = self.phase
        a = self.bits << 2 | ink(u-10) << 1 | ink(u-20)
        y = a ^ ((a >> 1) | (a >> 2))
        different = (y & 0x1ffffff) ^ LOW[(u-11) % 42]
        if not different:
            raise AssertionError("no departure in 25 cells")
        skip = (different & -different).bit_length()-1
        return Word(self.t+1, self.j-1+skip, self.width+2-skip, y >> skip)


def remote(n: int, bit: int, payload: str, backend: str = 'auto'):
    """Replay until the first report, plus the skipped or retained position."""
    row = reader(n, bit, payload)
    t = 42*n+24
    # A single-site detector, read at every ordinary tick including zero.
    windows = [(k, 0, 1) for k in range(t)]
    windows += [(t, -2, 4), (t+1, -1, 5), (t+2, 0, 1)]
    name, observed = sample(row, windows, backend)
    trace = observed[:-3]+[observed[-3][2], observed[-2][1], observed[-1]]
    assert trace.index('1') == t+1+bit
    assert observed[-3] == '110'+str(bit)
    second = int((payload+'1')[0])
    assert observed[-2][1:3] == f"{1-bit}{bit | second}"
    new = next(i for i in range(-1, 4) if int(observed[-2][i+1]) != plate(t+1, i))
    assert new == (0 if bit else 1+second)
    mark = Word.read(row).j
    assert t+1-mark >= 2*t+2
    return dict(backend=name, delay=t, address=t+1, initial_mark=mark,
                distance=t+1-mark, bit=bit, output=1-bit, advance=new+1, first=t+1+bit)


def replay(row: Row, ticks: int, backend: str = 'auto'):
    """Check the boundary and a fixed crossing detector on one actual cone."""
    if ticks < 0:
        raise ValueError("negative tick count")
    v = Word.read(row)
    windows, expected = [], []
    stats = dict(gates=0, high=0, losses=0, gains=0, crossing=None)
    seen = v.j > 0
    for k in range(ticks+1):
        for site, size in ((v.j-3, 10), (-21, 22)):
            windows.append((k, site, size))
            expected.append(''.join(str(v.at(site+i)) for i in range(size)))
        if seen:
            assert (v.at(0) != v.at(-21)) == (v.j == 0)
            if v.j == 0:
                stats['crossing'] = k
                seen = False
        if k == ticks:
            break
        z = v.next()
        if v.gate:
            assert z.at(v.j+1) == v.nor
            assert (z.width < v.width) == bool(v.nor)
            stats['gates'] += 1
            stats['high'] += v.nor
        stats['losses'] += int(z.width < v.width)
        stats['gains'] += int(z.width == v.width+2)
        v = z
    name, observed = sample(row, windows, backend)
    assert observed == expected
    return dict(backend=name, ticks=ticks, final_mark=v.j, width=v.width, **stats)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--read', type=int, help='compare both values at site 42*n+25')
    ap.add_argument('--payload', default='10101')
    ap.add_argument('--site', type=int, default=85, help='initial mark for ordinary runs')
    ap.add_argument('--ticks', type=int, default=1024)
    ap.add_argument('--backend', default='auto')
    args = ap.parse_args()
    if args.read is not None:
        for bit in (0, 1):
            print(remote(args.read, bit, args.payload, args.backend))
    else:
        print(replay(install(args.site, args.payload), args.ticks, args.backend))


if __name__ == "__main__":
    main()
