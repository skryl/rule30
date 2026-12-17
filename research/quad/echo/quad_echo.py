"""Replay a two-speed Rule 30 signal and its first physical return."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.quad.choice.quad_choice import MARK, STRIDE, station
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=1)
def background() -> str:
    return ''.join(station('01', (42*i) % 46)[::-1] for i in range(23))


def seed(m: int, armed: bool) -> Row:
    if m < 0:
        raise ValueError('negative turn address')
    body = ''.join(station('11' if armed and i == m else '01', (42*i) % 46)
                   for i in reversed(range(m+1)))
    offset = len(body) % len(background())
    left = background()[offset:] + background()[:offset]
    return Row(body + MARK[0].ljust(42, '0'), -len(body), left, '0')


def selector(i: int) -> tuple[int, int]:
    return 4228+7134*i, -1273-2132*i


@dataclass(frozen=True)
class Line:
    p: int
    d: int

    def __post_init__(self):
        if not 0 < self.d < self.p:
            raise ValueError('the line requires 0 < d < p')

    def index(self, s: int) -> int:
        q, r = divmod(s, self.d)
        return q*self.p+r

    def point(self, s: int) -> tuple[int, int]:
        i = self.index(s)
        return 2148+7088*i+46*s, -634-2178*i+46*s

    def walk(self, count: int):
        """A fixed periodic list of steps. Only the test limit uses count."""
        t, x, phase = 2148, -634, 0
        for _ in range(count):
            yield t, x
            phase += 1
            stride = 1
            if phase == self.d:
                phase, stride = 0, 1+self.p-self.d
            t += 7088*stride+46
            x += 46-2178*stride


def replay(m: int, line: Line, armed: bool = True, backend: str = 'auto',
           *, flip: bool = False, extra: int = 2):
    if extra < 0 or (flip and m < line.d):
        raise ValueError('extra must be nonnegative and a flip requires m >= d')
    row = seed(m, armed)
    hit = armed != flip
    checks = []

    def check(t, x, bit):
        checks.append((t, x, str(int(bit))))

    for i in range(m+1):
        t, x = selector(i)
        check(t-2114, x-2114, 1)
        check(t, x, not (armed and i == m))
    span = m+1 if hit else m+1+extra
    for s, (t, x) in enumerate(line.walk(span)):
        check(t, x, hit and s == m)
        if not flip:
            check(t-34, x-34, 0)
            check(t+7, x+7, 0)
        if hit and s == m:
            check(t+1, x, 1)
    checks.sort()
    name, observed = sample(row, [(t, x, 1) for t, x, _ in checks], backend,
                            flip=selector(m) if flip else None)
    for (t, x, expected), got in zip(checks, observed, strict=True):
        if got != expected:
            raise AssertionError((t, x, expected, got))
    return name, span, line.point(m) if hit else None


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('m', type=int)
    p.add_argument('--ratio', nargs=2, type=int, metavar=('P', 'D'), default=(5, 2))
    p.add_argument('--passive', action='store_true')
    p.add_argument('--flip', action='store_true', help='diagnostic only, invert selector once')
    p.add_argument('--backend', default='auto')
    args = p.parse_args()
    line = Line(*args.ratio)
    name, span, seen = replay(args.m, line, not args.passive, args.backend, flip=args.flip)
    print(name, 'diagnostic flip' if args.flip else 'ordinary orbit')
    print('Turn selector (tick, site)', selector(args.m))
    if seen is None:
        print('Quiet through', span, 'samples')
    else:
        print('First write at station', line.index(args.m), '(tick, site)', seen)


if __name__ == '__main__':
    main()
