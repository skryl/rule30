"""Observe a raw one-bit underflow or zero alarm on a fixed tilted line."""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.quad.choice.quad_choice import MARK, STRIDE, station
from research.general.rule30.rule30 import Row

CARDS = {'I': ('00', '01'), 'D': ('11', '01'),
         'Z': ('11', '10'), '.': ('00', '10')}
WIDTH = 2*STRIDE


@lru_cache(maxsize=92)
def instruction(op: str, phase: int) -> str:
    if op not in CARDS:
        raise ValueError('expected I, D, Z or .')
    first, second = CARDS[op]
    return station(second, (phase+42) % 46) + station(first, phase)


@lru_cache(maxsize=1)
def background() -> str:
    return ''.join(instruction('.', (84*i) % 46)[::-1] for i in range(23))


def seed(program: str) -> Row:
    """Local substitution at period 23, independent of any computed count."""
    body = ''.join(instruction(op, (84*i) % 46)
                   for i, op in reversed(list(enumerate(program))))
    offset = len(body) % len(background())
    left = background()[offset:]+background()[:offset]
    return Row(body+MARK[0].ljust(42, '0'), -len(body), left, '0')


def point(i: int) -> tuple[int, int]:
    return 2148+14222*i, -634-4310*i


def detector(program: str, count: int, backend: str = 'auto', *, flip: bool = False):
    """The actual detector sees exactly the same single cell per sample."""
    if count < 1:
        raise ValueError('the finite replay needs at least one sample')
    edit = intervention(program) if flip else None
    name, cells = sample(seed(program), [(*point(i), 1) for i in range(count)],
                         backend, flip=edit)
    return name, next((i for i, cell in enumerate(cells) if cell == '1'), None)


def intervention(program: str) -> tuple[int, int]:
    if not program.startswith(('II', 'ID')):
        raise ValueError('the intervention requires an II or ID prefix')
    return 16416, -4898 if program[1] == 'D' else -4910


def expected(program: str, flip: bool = False) -> int | None:
    """Source model for testing. This function is never called by detector."""
    if flip:
        intervention(program)
        program = 'I'+('D' if program[1] == 'I' else 'I')+program[2:]
    level = 0
    for i, op in enumerate(program):
        if op not in CARDS:
            raise ValueError('expected I, D, Z or .')
        if level == 0 and op in 'DZ':
            return i
        level += int(op == 'I')-int(op == 'D')
    return None


def gates(program: str, backend: str = 'auto', *, flip: bool = False):
    """Inspect actual active writes in a separate, wider replay."""
    edit = intervention(program) if flip else None
    checks = []
    level = 0
    for i, op in enumerate(program+'..'):
        t, x = point(i)
        delay = 46*level
        t, x = t+delay, x+delay
        q = int(op in 'DZ')
        checks.extend([(t-34, x-46, '1'), (t-34, x-34, '0'),
                       (t, x-12, str(q)), (t, x, str(q))])
        if flip and i == 1:
            if edit != (t, x if q else x-12):
                raise AssertionError('edit does not coincide with the selected write')
            checks.append((t+1, edit[1], '0'))
            break
        checks.extend([(t+1, x if q else x-12, '1'),
                       (t+7, x-5, '1'), (t+7, x+7, '0')])
        if level == 0 and q:
            break
        level += int(op == 'I')-int(op == 'D')
    checks.sort()
    _, values = sample(seed(program), [(t, x, 1) for t, x, _ in checks],
                       backend, flip=edit)
    for (t, x, want), got in zip(checks, values, strict=True):
        if got != want:
            raise AssertionError((t, x, want, got))


def replay(program: str, backend: str = 'auto', *, flip: bool = False, extra: int = 2):
    if extra < 0:
        raise ValueError('extra samples must be nonnegative')
    count = max(1, len(program)+extra)
    name, actual = detector(program, count, backend, flip=flip)
    want = expected(program, flip)
    if actual != want:
        raise AssertionError((program, actual, want))
    gates(program, backend, flip=flip)
    return name, actual


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('program', help='I increment, D decrement, Z test zero, . idle')
    p.add_argument('--backend', default='auto')
    p.add_argument('--flip', action='store_true', help='diagnostic second write only')
    p.add_argument('--extra', type=int, default=2)
    args = p.parse_args()
    name, hit = replay(args.program, args.backend, flip=args.flip, extra=args.extra)
    print(name, 'diagnostic edit' if args.flip else 'ordinary orbit')
    if hit is None:
        print('Quiet for', max(1, len(args.program)+args.extra), 'samples')
    else:
        print('First high at sample', hit, '(tick, site)', point(hit))


if __name__ == '__main__':
    main()
