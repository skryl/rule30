"""A fixed 24-tick Rule 30 walk through every pair of natural amounts."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

P = 24
BASE = Row('10011101100', 0, '0', '0000010111')
PATH = ((0, 1, 0, 1, 1, 3, 2, 0), (0, 2, 0, 1, 1, 0, 2, 0))


def _drive():
    # Only the right edge supplies these 24 pairs in the moving frame.
    word = int(cone(BASE, 0, 2*P)[::-1], 2)
    for _ in range(P):
        yield ((word & 1) << 1) | int(bool(word & 3))
        word ^= word >> 1 | word >> 2


DRIVE = tuple(_drive())


@lru_cache(maxsize=128)
def _slice(phase: int, width: int) -> int:
    # Bit zero denotes ray -1. The right two control bits are exact.
    x, mask = 0, (1 << width)-1
    for _ in range(phase):
        for drive in DRIVE:
            x ^= (x << 1 | x << 2 | drive) & mask
    return x


@lru_cache(maxsize=None)
def distance(i: int) -> int:
    width = 64
    while not (v := _slice(1 << i, width)):
        width *= 2
    return (v & -v).bit_length()


@lru_cache(maxsize=None)
def reference(k: int, d: int) -> int:
    j = distance(2*k+2)
    return (_slice(d << (2*k), j) >> (j-1)) & 1


@lru_cache(maxsize=None)
def mode(k: int) -> int:
    return reference(k, 1) ^ reference(k, 3)


def put(n: int, v: bool) -> int:
    return 4*n + (3 if v == (n % 2 == 0) else 0)


def start(x: int, y: int, h: int = 0) -> int:
    if min(x, y, h) < 0:
        raise ValueError('negative input')
    n = 2 << (2*h)
    for w in range(x+y):
        n = put(put(n, w < y), w < x)
    return n


@lru_cache(maxsize=4)
def seed(rank: int, backend: str = 'auto') -> Row:
    if rank < 0:
        raise ValueError('negative rank')
    t = P*(rank+1)
    _, (bits,) = sample(BASE, [(t, -t, 2*t+len(BASE.data))], backend)
    return Row(bits, -2*t, BASE.left, BASE.right)


@dataclass(frozen=True)
class State:
    rank: int
    x: int
    y: int

    @property
    def amounts(self) -> tuple[int, int]:
        return self.x.bit_count(), self.y.bit_count()

    def toggle(self, k: int, bank: int) -> State:
        return State(self.rank+1, self.x ^ ((1-bank) << k), self.y ^ (bank << k))


def state(rank: int) -> State:
    if rank < 0:
        raise ValueError('negative rank')
    words = [0, 0]
    n, k = rank, 0
    while n:
        # Many digits are independent of the physical polarity. This
        # includes all digits in a freshly installed pair of amounts.
        digit = n % 8
        cell = PATH[0][digit]
        if cell != PATH[1][digit]:
            cell = PATH[mode(k)][digit]
        words[k % 2] |= (cell & 1) << k
        words[1-k % 2] |= (cell >> 1) << k
        n //= 4
        k += 1
    return State(rank, *words)


def decode(row: Row) -> tuple[int, State]:
    """Use the left edge and the last mismatch with the ten-site shift."""
    d = row.data+(row.right*10)[:10]
    mark = next((i for i in range(len(d)-11, -1, -1) if d[i] != d[i+10]), None)
    if mark is None:
        raise ValueError('missing high mark')
    t = mark+row.start-10
    phase, rem = divmod(t-row.start-d.index('1'), 2*P)
    if rem or phase < 1 or t < 0:
        raise ValueError('missing left edge or wrong phase')
    return t, state(phase-1)


def instruction(row: Row, t: int) -> tuple[int, int, int, bool]:
    """Infer address, target and sign directly from raw observations."""
    d = 1
    while not row[t-d]:
        if t-d < row.start:
            raise ValueError('no hit')
        d += 1
    i = 0
    while distance(i) < d:
        i += 1
    if distance(i) != d:
        raise ValueError('unexpected stop')
    k = i//2
    tag = row[t-distance(2*k+2)]
    if i % 2:
        bank = mode(k)
        up = (tag ^ reference(k, 2)) & mode(k)
    else:
        j = distance(2*k+1)
        arm = row[t-j] ^ ((_slice(1 << (2*k), j) >> (j-1)) & 1)
        bank = tag ^ reference(k, 3)
        up = not (bank if arm else ((tag ^ reference(k, 1)) & mode(k)))
    return i, k, bank ^ (k % 2), bool(up)


def _scan(events: list, t: int, i: int):
    d = distance(i)
    for j in range(d//2):
        events.append((t+j, t-j-1, 2, '01'))
    if d % 2:
        events.append((t+d//2, t-d//2-1, 2, '11'))
    else:
        events.append((t+d//2, t-d//2, 1, '0'))
    for a in range(i+1):
        j = distance(a)
        events.append((t+(j+1)//2, t+(j+1)//2-j, 1, str(int(a != i))))


def replay(rank: int, steps: int = 10, backend: str = 'auto'):
    if steps < 0:
        raise ValueError('negative duration')
    row = seed(rank, backend)
    events = []
    for k in range(steps+1):
        t = P*k
        events.append((t, row.start-t, 2*t+21-row.start, None))
        phase = rank+k+1
        _scan(events, t, (phase & -phase).bit_length()-1)
    events.sort(key=lambda z: z[0])
    name, windows = sample(row, [z[:3] for z in events], backend)
    trace = []
    for (t, j, _, expected), bits in zip(events, windows, strict=True):
        if expected is not None:
            if bits != expected:
                raise AssertionError((t, j, bits, expected))
            continue
        obs = Row(bits, j, BASE.left, BASE.right)
        tick, s = decode(obs)
        if (tick, s.rank) != (t, rank+t//P):
            raise AssertionError((t, tick, s.rank))
        if cone(obs, t, t+21) != cone(BASE, 0, 21):
            raise AssertionError((t, 'source'))
        if (obs[t-5], obs[t-6]) != (s.x & 1, s.y & 1):
            raise AssertionError((t, 'raw register'))
        i, k, bank, up = instruction(obs, t)
        after = s.toggle(k, bank)
        if state(s.rank+1) != after or ((s.x, s.y)[bank] >> k & 1) == up:
            raise AssertionError((t, i, s, after, bank, up))
        trace.append((s, i, bank, up))
    return name, trace


def diagnose(k: int, h: int = 0, backend: str = 'auto'):
    """Change just the parent's contact write, then sample both child decisions."""
    if min(k, h) < 0:
        raise ValueError('negative address or high part')
    span = 1 << (2*k)
    start_at = 4*span*(8*h+1)-1
    x = seed(start_at, backend)
    d = distance(2*k+2)
    write = (d+1)//2
    where = (write, write-d)
    second = 4*span*P
    dates = [second, second+span*P, second+3*span*P]
    windows = [(write, write-d, 1)]
    windows.extend((t, t-d, d) for t in dates)
    if k == 0:
        windows.append((second+2*P, second+2*P-6, 2))
    windows.sort()
    name, plain = sample(x, windows, backend)
    _, edited = sample(x, windows, backend, flip=where)
    target = {dates[0]: 0, dates[1]: reference(k, 1), dates[2]: reference(k, 3)}
    for (t, _, _), a, b in zip(windows, plain, edited, strict=True):
        if t == write:
            if a != '0' or b != '0':
                raise AssertionError('wrong write')
        elif t in dates:
            if a[0] != str(target[t]) or a[1:] != b[1:] or a[0] == b[0]:
                raise AssertionError((t, a, b))
        elif (a, b) != ('10', '01'):
            raise AssertionError(('Y,X', a, b))
    return name, where, dates


def nor(x: int, y: int, flip: bool = False, h: int = 0, backend: str = 'auto'):
    """Diagnostic table after the initial Y allocation at rank 32h+1."""
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError('nonbinary record')
    a = seed(32*h+1, backend)
    i = -6-a.start
    row = Row(a.data[:i]+f'{y}{x}'+a.data[i+2:], a.start, a.left, a.right)
    _, (before, after) = sample(row, [(48, 39, 2), (72, 63, 1)], backend,
                                flip=(48, 40) if flip else None)
    return int(before[1]), int(before[0]) ^ int(after)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rank', type=int, nargs='?', default=0)
    parser.add_argument('--steps', type=int, default=12)
    parser.add_argument('--flip', type=int, metavar='CHILD_SLOT')
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    if args.flip is not None:
        print(diagnose(args.flip, backend=args.backend))
    else:
        engine, visits = replay(args.rank, args.steps, args.backend)
        print(engine)
        print(' tick  X  Y  X bits   Y bits   hit   next')
        for j, (s, i, b, up) in enumerate(visits):
            print(f'{P*j:5} {s.amounts[0]:2} {s.amounts[1]:2} '
                  f'{s.x:7b}  {s.y:7b}    {i:2}   {"+" if up else "-"}{"XY"[b]}[{i//2}]')
