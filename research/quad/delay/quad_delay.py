"""A variable-speed Rule 30 scan, a weight test and a conditional read.

The receiver depends only on word length, requested weight and payload.
One marker is installed at the start of the row. All observations below
sample the ordinary orbit without intervening edits.
"""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.quad.glider.quad_glider import ACTIVE, BASE, PAD, hidden, word
from research.general.rule30.rule30 import Row, binary, words

WIDTH = 2524
PERIOD = 46
MARK = word(23, 5)
ROUTES = ('ADADDADADDAAADBBBD', 'ADADBDBDBADBDDBBBD')


def build(plan: str) -> str:
    """Encounter order is right to left. B is A delayed by 23 ticks."""
    blocks = []
    phase = 9
    for label in plan:
        columns, shift = (PAD, 4) if label == 'D' else (ACTIVE, 6)
        t = (phase + 23*(label == 'B')) % PERIOD
        blocks.append(''.join(str(x >> t & 1) for x in columns))
        phase = (phase + shift) % PERIOD
    assert phase == 9
    return ''.join(reversed(blocks))


RECORDS = tuple(map(build, ROUTES))
SIGNAL = tuple(hidden.evolve(BASE, 13+t) & 3 for t in range(PERIOD))


def edge(units: int) -> tuple[int, int]:
    """Pack the waiting temporal key repeated for the desired duration."""
    a = sum((v & 1) << t for t, v in enumerate(SIGNAL))
    y = sum(bool(v) << t for t, v in enumerate(SIGNAL))
    repeat = ((1 << (PERIOD*units)) - 1) // ((1 << PERIOD) - 1)
    return a*repeat, y*repeat


@lru_cache(maxsize=64)
def prepare(n: int, target: int, width: int | None) -> tuple[str, str]:
    """Force zero on negative rays at tick 46*(41*n+target).

    For width=None follow the finite temporal key to a repeated state.
    The resulting left period may depend on n and target.
    """
    if not 0 <= target <= n or (width is not None and width < max(1, 92*n)):
        raise ValueError('expected 0 <= target <= length and width >= max(1, 92*length)')
    units = 41*n + target
    ticks = PERIOD*units
    a, y = edge(units)
    anchor, start = (a, y), 0
    bits = []
    while width is None or len(bits) < width:
        if width is None:
            if bits and (a, y) == anchor:
                return ''.join(bits[:start][::-1]), ''.join(bits[start:])
            if len(bits) == 2*start + 1:
                anchor, start = (a, y), len(bits)
        b = y.bit_count() & 1
        bits.append(str(b))
        a, y = hidden.prepend(a, y, ticks, b)
    return ''.join(reversed(bits)), '0'


@lru_cache(maxsize=32)
def address(level: int) -> int:
    """First departure from a blank receiver after 46*2^level ticks."""
    units = 1 << level
    a, y = edge(units)
    for d in range(1, 92*units):
        if y.bit_count() & 1:
            return d
        a, y = hidden.prepend(a, y, PERIOD*units, 0)
    raise AssertionError('missing address')


def initial(bits: str, target: int, payload: int = 0, width: int | None = None) -> Row:
    """Input bits are in increasing site order. The pulse enters from the right."""
    n = len(binary(bits))
    if payload not in (0, 1) or width is None and payload:
        raise ValueError('supply a single bit and use zero for an unbounded receiver')
    low, left = prepare(n, target, width)
    # The last prepared site cannot influence any higher one.
    if payload:
        low = str(1-int(low[0])) + low[1:]
    high = ''.join(RECORDS[int(b)] for b in bits) + MARK
    return Row(low + high, -len(low), left, '0')


def crossing(t: int, d: int, b: int):
    """The exact physical read and write positions at distance d."""
    read = t + d//2
    write = t + (d+1)//2
    yield read, read-d, str(b ^ int(d % 2 == 0))
    yield write, write-d, str(1-b)


def observations(bits: str, target: int, payload: int, width: int | None):
    t = 0
    for i in reversed(range(len(bits))):
        b = int(bits[i])
        j = WIDTH*i
        yield t, t+j, RECORDS[b] + MARK
        # Sample the quiet rail over each crossing in both time phases.
        for delay in (1, 23, 101, 1885 + 46*b):
            yield t+delay, t+j+delay, word(SIGNAL[delay % PERIOD], 2)
        t += PERIOD*(41+b)
    yield t, t, MARK
    gap = abs(bits.count('1') - target)
    if gap:
        d = address((gap & -gap).bit_length()-1)
        yield t, t-d, '1' + '0'*(d-1)
        yield from crossing(t, d, 1)
    elif width is not None:
        yield t, t-width, str(payload) + '0'*(width-1)
        yield from crossing(t, width, payload)
    else:
        # Only a finite sample of the infinite all-blank conclusion.
        yield t, t-512, '0'*512
        for delay in (1, 16, 128, 256):
            yield t+delay, t-delay-1, '01'


def replay(bits: str, target: int, payload: int = 0, width: int | None = None,
           backend: str = 'auto') -> tuple[str, int, int | None]:
    x = initial(bits, target, payload, width)
    expected = sorted(observations(bits, target, payload, width))
    method, windows = sample(x, [(t, i, len(w)) for t, i, w in expected], backend)
    for (t, i, w), got in zip(expected, windows, strict=True):
        if got != w:
            raise AssertionError((bits, target, t, i, w[:80], got[:80]))
    gap = abs(bits.count('1') - target)
    distance = address((gap & -gap).bit_length()-1) if gap else width
    return method, PERIOD*(41*len(bits) + bits.count('1')), distance


def check(backend: str = 'auto') -> None:
    cases = 0
    for bits in [*words(3), '101010', '1011001001']:
        for k in range(len(bits)+1):
            for b in (0, 1):
                method, _, _ = replay(bits, k, b, 92*len(bits)+1, backend)
                cases += 1
    for bits in ('0', '1', '10'):
        for k in range(len(bits)+1):
            method, _, _ = replay(bits, k, backend=backend)
            cases += 1
    print(f'Passed {cases} first scans using {method}.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bits', nargs='?', default='10110')
    parser.add_argument('--target', type=int, default=3)
    parser.add_argument('--bit', type=int, choices=(0, 1), default=0)
    parser.add_argument('--width', type=int)
    parser.add_argument('--unbounded', action='store_true',
                        help='use the input-length-dependent periodic left background')
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check(args.backend)
        return
    if args.unbounded and (args.width is not None or args.bit):
        parser.error('the unbounded version takes no width or nonzero payload')
    width = args.width
    if not args.unbounded and width is None:
        width = 92*len(args.bits)+1
    try:
        method, t, d = replay(args.bits, args.target, args.bit, width, args.backend)
    except ValueError as error:
        parser.error(str(error))
    print(f'{method}, weight {args.bits.count("1")}, target {args.target}, arrival tick {t}')
    if width is None:
        print(f'Left period {len(initial(args.bits, args.target).left)}')
    if d is None:
        print('Matched. The first 512 receiver rays were blank.')
    elif d == width:
        print(f'Matched. At distance {d} read {args.bit} and wrote {1-args.bit}.')
    else:
        print(f'Missed. The scan met a 1 at distance {d} and wrote 0.')


if __name__ == '__main__':
    main()
